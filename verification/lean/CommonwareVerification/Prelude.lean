module

public import Aeneas

/-! The Aeneas build that extracts every verification crate names its result monad `RustM`. This
makes it the Aeneas library's `Result`. Each extraction includes this module (`extract.sh`). -/

@[expose] public section

namespace Aeneas.Std
abbrev RustM := Result
namespace RustM
export Aeneas.Std.Result (ok fail)
end RustM
end Aeneas.Std
