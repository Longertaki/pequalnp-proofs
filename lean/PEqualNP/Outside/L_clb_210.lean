import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_210 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 17 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4972 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4972 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 22]⟩], 24⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
