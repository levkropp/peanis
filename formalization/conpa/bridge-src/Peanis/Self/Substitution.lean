import Peanis.Self.Finite

namespace Peanis.Self
set_option genInjectivity false

/-- First-order syntax for each substitution reachable during checking. -/
inductive Action where
  | upN | upS
  | atN (a : Term)
  | atS (i : Nat)
  | step
  | liftN (r : Action)
  | liftS (r : Action)
  deriving Repr

def Action.denote : Action → Sub
  | .upN => { num := fun i => .var (i+1) }
  | .upS => { set := Nat.succ }
  | .atN a => { num := push a Term.var }
  | .atS j => { set := push j id }
  | .step => { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
  | .liftN r => r.denote.liftN
  | .liftS r => r.denote.liftS

end Peanis.Self
