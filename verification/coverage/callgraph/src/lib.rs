//! Writes the call graph of a crate, from its MIR, for the claim coverage report.
//!
//! For every function, method, closure and coroutine body of the crate, records its span and the
//! functions it may call or create: every function item its MIR names (calls, and functions
//! passed as values) and every closure or coroutine it builds. A call that resolves to one
//! implementation is recorded as that implementation. A call of a trait method that does not
//! resolve, because the receiver is generic or a trait object, is recorded as the trait method
//! and, for the crate's own traits, every implementation of it in the crate: the graph
//! over-approximates dispatch on the crate's traits and ignores generic dispatch to the crate's
//! implementations of foreign traits, such as `Iterator` or the codec's `Write`. Calls inside
//! other crates' functions are not followed either.
//!
//! The graph is written as JSON to `$CLAIM_CALLGRAPH_OUT/<crate>.json`. The lint reports
//! nothing.

#![feature(rustc_private)]
#![warn(unused_extern_crates)]

extern crate rustc_hir;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_hir::{
    def::DefKind,
    def_id::{DefId, LOCAL_CRATE},
};
use rustc_lint::{LateContext, LateLintPass};
use rustc_middle::{
    mir::{visit::Visitor, AggregateKind, ConstOperand, Location, Rvalue},
    ty::{self, GenericArgsRef, Instance, InstanceKind, TyCtxt},
};
use rustc_span::{FileName, Span};
use serde_json::{json, Value};
use std::collections::HashMap;

dylint_linting::declare_late_lint! {
    /// ### What it does
    ///
    /// Writes the crate's call graph to `$CLAIM_CALLGRAPH_OUT/<crate>.json` when that
    /// variable is set. It reports nothing.
    ///
    /// ### Why is this bad?
    ///
    /// Nothing is bad: the graph feeds the claim coverage report.
    pub CLAIM_CALLGRAPH,
    Warn,
    "writes the call graph for the claim coverage report"
}

/// The nodes of the graph, numbered in the order they are first seen.
struct Graph<'tcx> {
    tcx: TyCtxt<'tcx>,
    ids: HashMap<DefId, usize>,
    nodes: Vec<DefId>,
}

impl<'tcx> Graph<'tcx> {
    fn id(&mut self, def_id: DefId) -> usize {
        if let Some(&id) = self.ids.get(&def_id) {
            return id;
        }
        let id = self.nodes.len();
        self.ids.insert(def_id, id);
        self.nodes.push(def_id);
        id
    }

    /// File and first and last lines of `span`, if it is in a real file.
    fn location(&self, span: Span) -> Option<(String, usize, usize)> {
        let sm = self.tcx.sess.source_map();
        let lo = sm.lookup_char_pos(span.lo());
        let hi = sm.lookup_char_pos(span.hi());
        let file = match &lo.file.name {
            FileName::Real(real) => real.local_path()?.display().to_string(),
            _ => return None,
        };
        Some((file, lo.line, hi.line))
    }
}

/// Collects the callees of one body.
struct Callees<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    out: &'a mut Vec<(DefId, &'static str)>,
}

impl<'tcx> Callees<'_, 'tcx> {
    fn function(&mut self, def_id: DefId, args: GenericArgsRef<'tcx>) {
        match Instance::try_resolve(self.tcx, self.typing_env, def_id, args) {
            Ok(Some(instance)) => match instance.def {
                InstanceKind::Item(item) => self.out.push((item, "static")),
                InstanceKind::Virtual(item, _) => self.dispatch(item),
                other => self.out.push((other.def_id(), "shim")),
            },
            _ => self.dispatch(def_id),
        }
    }

    /// A trait method whose implementation is not known: the method and, if the trait is the
    /// crate's own, every implementation of it in the crate. A foreign trait's local
    /// implementations are left out: for traits such as `Iterator` or the codec's `Write` they
    /// would connect every generic loop or writer to every implementation in the crate.
    fn dispatch(&mut self, def_id: DefId) {
        self.out.push((def_id, "trait"));
        let Some(trait_id) = self.tcx.trait_of_assoc(def_id) else {
            return;
        };
        if !trait_id.is_local() {
            return;
        }
        for &imp in self.tcx.all_impls(trait_id).collect::<Vec<_>>().iter() {
            if !imp.is_local() {
                continue;
            }
            if let Some(&item) = self.tcx.impl_item_implementor_ids(imp).get(&def_id) {
                self.out.push((item, "dispatch"));
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for Callees<'_, 'tcx> {
    fn visit_const_operand(&mut self, constant: &ConstOperand<'tcx>, location: Location) {
        if let ty::FnDef(def_id, args) = *constant.const_.ty().kind() {
            self.function(def_id, args.skip_binder());
        }
        self.super_const_operand(constant, location);
    }

    fn visit_rvalue(&mut self, rvalue: &Rvalue<'tcx>, location: Location) {
        if let Rvalue::Aggregate(kind, _) = rvalue {
            match **kind {
                AggregateKind::Closure(def_id, _)
                | AggregateKind::Coroutine(def_id, _)
                | AggregateKind::CoroutineClosure(def_id, _) => self.out.push((def_id, "body")),
                _ => {}
            }
        }
        self.super_rvalue(rvalue, location);
    }
}

impl<'tcx> LateLintPass<'tcx> for ClaimCallgraph {
    fn check_crate_post(&mut self, cx: &LateContext<'tcx>) {
        let Ok(dir) = std::env::var("CLAIM_CALLGRAPH_OUT") else {
            return;
        };
        let tcx = cx.tcx;
        let mut graph = Graph {
            tcx,
            ids: HashMap::new(),
            nodes: Vec::new(),
        };
        let mut bodies = Vec::new();
        let mut edges = Vec::new();
        for local in tcx.hir_body_owners() {
            let def_id = local.to_def_id();
            if !matches!(
                tcx.def_kind(def_id),
                DefKind::Fn | DefKind::AssocFn | DefKind::Closure | DefKind::SyntheticCoroutineBody
            ) || !tcx.is_mir_available(def_id)
            {
                continue;
            }
            let caller = graph.id(def_id);
            let span = tcx.hir_span_with_body(tcx.local_def_id_to_hir_id(local));
            bodies.push((caller, span));
            let body = tcx.optimized_mir(def_id);
            let mut out = Vec::new();
            Callees {
                tcx,
                typing_env: ty::TypingEnv::post_analysis(tcx, def_id),
                out: &mut out,
            }
            .visit_body(body);
            for (callee, how) in out {
                let callee = graph.id(callee);
                edges.push(json!([caller, callee, how]));
            }
        }
        let spans: HashMap<usize, Span> = bodies.into_iter().collect();
        let nodes: Vec<Value> = graph
            .nodes
            .clone()
            .into_iter()
            .enumerate()
            .map(|(id, def_id)| {
                let mut node = json!({
                    "name": tcx.def_path_str(def_id),
                    "crate": tcx.crate_name(def_id.krate).to_string(),
                    "kind": format!("{:?}", tcx.def_kind(def_id)),
                    "body": spans.contains_key(&id),
                });
                let span = spans
                    .get(&id)
                    .copied()
                    .or_else(|| def_id.is_local().then(|| tcx.def_span(def_id)));
                if let Some((file, lo, hi)) = span.and_then(|span| graph.location(span)) {
                    node["file"] = json!(file);
                    node["lo"] = json!(lo);
                    node["hi"] = json!(hi);
                }
                node
            })
            .collect();
        let path = std::path::Path::new(&dir).join(format!("{}.json", tcx.crate_name(LOCAL_CRATE)));
        let graph = json!({ "nodes": nodes, "edges": edges });
        std::fs::write(&path, graph.to_string()).expect("cannot write the call graph");
    }
}
