import Mathlib
import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace PEqualNP.Outside.L_meta_54057_aux
def witness : Circuit := {
 gates := [{op := .or, inputs := [3,4]}, {op := .not, inputs := [6]}, {op := .and, inputs := [0,7]}, {op := .or, inputs := [1,6]}, {op := .and, inputs := [2,9]}, {op := .and, inputs := [1,5]}, {op := .and, inputs := [3,4]}, {op := .or, inputs := [8,10]}, {op := .or, inputs := [11,13]}, {op := .or, inputs := [12,14]}]
 output := 15
}
end PEqualNP.Outside.L_meta_54057_aux

theorem PEqualNP.Outside.L_meta_54057 : ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6,
    C.eval (List.ofFn fun k : Fin 6 => decide (k=i ∨ k=j)) = (4294951 : Nat).testBit (6*min i.val j.val+max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_54057_aux.witness, ?_, by decide, by decide⟩
  simp [FanInTwo,PEqualNP.Outside.L_meta_54057_aux.witness]
