import Peanis.Direct
import Peanis.Interface
open Peanis Lean
namespace Tests.Direct
def target : Form := .eq .zero .zero
def certificate : Proof := .law (.refl .zero)
run_cmd PeanisMeta.Direct.install ``target ``certificate `Tests.Direct.proof
theorem exact : Derives .pa [] target := proof
#print axioms exact

def badCert : Proof := .hole
def otherTarget : Form := .bot
-- Declared data with a computation instead of constructor syntax is not
-- accepted by the restricted decoder, even if its value would be valid.
def arbitraryCert (d : Proof := certificate) := d
def indirectCert : Proof := arbitraryCert certificate

run_cmd do
  let env ← getEnv
  let some (.defnInfo d) := env.find? ``indirectCert | throwError "missing indirect test"
  if (PeanisMeta.Direct.decode d.value).isSome then throwError "indirect data was accepted"
  for (p,d) in [(``target,``badCert),(``otherTarget,``certificate),(``target,``indirectCert)] do
    let mut rejected := false
    try
      PeanisMeta.Direct.install p d `Tests.Direct.invalid
    catch _ => rejected := true
    unless rejected do throwError "invalid or wrong-target proof was accepted"
  let axioms ← collectAxioms ``exact
  unless axioms.isEmpty do throwError "direct test used axioms"

#eval show IO Unit from do
  let line n := "'Replay." ++ n ++ "' does not depend on any axioms\n"
  let original := line "exportedNegative" ++ line "exported"
  let direct := line "directProof" ++ line "paProof" ++ line "paSound" ++ line "paConsistent" ++ original
  unless Interface.directReplayPassed 0 direct &&
      !Interface.directReplayPassed 1 direct &&
      !Interface.directReplayPassed 0 original &&
      !Interface.directReplayPassed 0 (direct.replace (line "paSound") "") do
    throw (IO.userError "incomplete direct stock audit acceptance")

-- The untrusted proof-term generator lives outside the PA calculus
-- namespace; its generated metaprogram equations may use standard Lean
-- metatheory. Original Audit.lean remains unchanged, and every emitted
-- proof theorem is still required to have an empty axiom closure.
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name,d) in env.constants do
    if Name.isPrefixOf `PeanisMeta.Direct (privateToUserName name) then
      if let .axiomInfo _ := d then throwError "generator declared an axiom {name}"
      if d.isTheorem then
        let deps ← collectAxioms name
        unless deps.all (fun n => n == ``propext || n == ``Quot.sound || n == Name.str `Classical "choice") do
          throwError "unexpected generator theorem axioms {name}: {deps}"
        count := count+1
  unless count > 0 do throwError "generator audit saw no theorem declarations"
  logInfo m!"audited {count} untrusted metaprogram theorems; actual PA witness remains zero axioms"
end Tests.Direct