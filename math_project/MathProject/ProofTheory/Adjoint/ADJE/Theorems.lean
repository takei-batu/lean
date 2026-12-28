import MathProject.ProofTheory.Adjoint.ADJE.DoI
import MathProject.ProofTheory.Adjoint.ADJE.CutElim
import MathProject.ProofTheory.Adjoint.ADJE.IdExp
import MathProject.ProofTheory.Adjoint.ADJE.SFP

/-!
# Main Theorems for ADJE (Re-export)

Aggregates the four main metatheorems for `ADJE`:
1. `ADJE.DoI`: Declaration of Independence preservation (`DoI_Preservation`)
2. `ADJE.CutElim`: Cut Elimination (`cut_with`, `cut_free`, `Cut_Elimination`)
   (with `Multicut`, `Cut`, and `Cut_Admissible` re-exported via `ADJE.Multicut`)
3. `ADJE.IdExp`: Identity Expansion (`atomic_id`, `expand_id`, `Identity_Expansion`)
4. `ADJE.SFP`: Subformula Property (`Subformula_Property`)
-/
