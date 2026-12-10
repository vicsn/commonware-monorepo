module

public import CommonwareMerkle.MultiHonest
public import CommonwareMerkle.MultiSort

/-! # The peaks of a multi-proof from the honest nodes

`multi_peaks` returns the honest digests of the peaks when the proof lists every node. Checked;
nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

variable (law : Lawful H A nodes) {AE : core.convert.AsRef E (Slice Std.U8)}
  (ae : ∀ e, ∃ s, AE.as_ref e = ok s)

include law ae in
/-- `multiPeaksN` over valid peaks gives the honest digests of the peaks. -/
theorem multiPeaksN_honest (els : List E) (inputs : multi.Multi E D)
    (entries : List (Std.U64 × D)) (hl : Lists inputs entries) (hc : Chosen ae els inputs)
    (hels : els.length ≤ U64.max) (peaks : List element.Peak) :
    ∀ (k lo x n : Nat), ValidFrom (peaks.drop k) x n → n ≤ els.length →
      lo ≤ inputs.locations.length →
      (∀ j (hj : j < inputs.locations.length), lo ≤ j → x ≤ inputs.locations.val[j].val ∧
        inputs.locations.val[j].val < n) →
      (∀ e ∈ peakEntriesN law (elemOf ae els) (peaks.drop k), e ∈ entries) →
      multiPeaksN law ae inputs peaks k lo = some ((peaks.drop k).map (peakDigestN law (elemOf ae els))) := by
  intro k
  induction hd : peaks.length - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
  intro lo x n hv hn hlo hlocs hent
  by_cases hk : peaks.length ≤ k
  · rw [multiPeaksN_nil law ae inputs peaks k lo hk]
    have hdrop : peaks.drop k = [] := List.drop_eq_nil_of_le hk
    rw [hdrop] at hv
    simp only [ValidFrom] at hv
    have : lo = inputs.locations.length := by
      by_contra hne
      have := hlocs lo (by omega) (Nat.le_refl _)
      omega
    simp [hdrop, this]
  · have hk' : k < peaks.length := by omega
    obtain ⟨hstart, hh, hmax, hv'⟩ := validFrom_head peaks k x n hk' hv
    set pk := peaks[k] with hpk
    have hle := validFrom_le _ _ _ hv'
    have hbd := multiPeaks_splitN_bounds inputs.locations.val lo inputs.locations.length
      (pk.start.val + 2 ^ pk.height.val) hlo
    have hP := splitN_part inputs.locations.val (sorted_of_asc _ hc.asc) lo inputs.locations.length
      (pk.start.val + 2 ^ pk.height.val) hlo (by simp [Slice.length])
    have hdrop : peaks.drop k = pk :: peaks.drop (k + 1) := List.drop_eq_getElem_cons hk'
    rw [hdrop] at hent
    simp only [peakEntriesN] at hent
    have hentp : ∀ e ∈ entriesN law (elemOf ae els) pk.position pk.height.val pk.start.val, e ∈ entries :=
      fun e he => hent e (List.mem_append_left _ he)
    have hentr : ∀ e ∈ peakEntriesN law (elemOf ae els) (peaks.drop (k + 1)), e ∈ entries :=
      fun e he => hent e (List.mem_append_right _ he)
    set hi := splitN inputs.locations.val lo inputs.locations.length
      (pk.start.val + 2 ^ pk.height.val) with hhi
    have hroot : witnessN inputs pk.position.val =
        some (treeN law (elemOf ae els) pk.position pk.height.val pk.start.val) :=
      witnessN_entry inputs entries hl pk.position _
        (hentp _ (entriesN_mem_root law (elemOf ae els) pk.position pk.height.val pk.start.val))
    have hch : childMN law ae inputs pk.position pk.height.val pk.start.val lo hi
        (decide (hi - lo ≠ inputs.locations.length)) =
        some (treeN law (elemOf ae els) pk.position pk.height.val pk.start.val) := by
      unfold childMN
      by_cases he : hi ≤ lo
      · simp only [pickN, decide_eq_true he, ite_true]
        exact hroot
      · have hlt : lo < hi := by omega
        have hr := rebuildMN_honest law ae els inputs entries hl hc hels pk.height.val
          pk.position pk.start.val lo hi hh (by omega) hlt hbd.2
          (fun j hj h1 h2 => by
            refine ⟨?_, ?_⟩
            · have := hlocs j hj h1; omega
            · exact hP.1 j hj h1 h2 |> fun h => by omega)
          hentp
        simp only [pickN, decide_eq_true_eq, he, ite_false, hr, hroot]
        split <;> simp
    rw [multiPeaksN_succ law ae inputs peaks k lo hk' pk rfl hi hhi
      (decide (hi - lo ≠ inputs.locations.length)) (by simp), hch]
    simp only
    have hnext := ih (peaks.length - (k + 1)) (by omega) (k + 1) rfl hi
      (x + 2 ^ pk.height.val) n hv' hn hbd.2 (fun j hj h1 => by
        have := hP.2 j hj h1 hj
        have h2 := hlocs j hj (by omega)
        omega) hentr
    rw [hnext, hdrop]
    simp [peakDigestN]

end commonware_verification_merkle.formal
