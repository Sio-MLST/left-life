import Lean

open Lean Elab Command Term Meta

namespace Rule110

syntax "memo " ident " : " term " := " term : command

elab_rules : command
  | `(memo $id : $ty := $val) => do
    let lit : Term ← liftTermElabM do
      let e ← elabTerm (← `((Lean.toExpr ($val : $ty) : Lean.Expr))) (some (mkConst ``Expr))
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      let v ← unsafe evalExpr Expr (mkConst ``Expr) e
      PrettyPrinter.delab v
    elabCommand (← `(def $id : $ty := $lit))
    let eqId := mkIdent (id.getId.appendAfter "_eq")
    elabCommand (← `(theorem $eqId : $id = $val := by decide +kernel))

end Rule110
