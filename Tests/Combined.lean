import Peanis.Export
namespace Tests.Combined
open Peanis Peanis.Export
/-- Experimental CLI shares the body without changing either source string. -/
theorem linkedExact (p : Form) (d : Proof) :
    (sourceCheckedPair p d).1 = sourceCheckedLinked p d := rfl
theorem standaloneExact (p : Form) (d : Proof) :
    (sourceCheckedPair p d).2 = sourceChecked p d := rfl
end Tests.Combined
