import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54016 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2199098 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩], 15⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
