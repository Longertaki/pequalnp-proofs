import Mathlib
import PEqualNP.Defs

/- A vertex cover of the 42 point graph, its left half. -/

theorem PEqualNP.Outside.L_meta_115640 :
    ∃ T : Finset (Fin 42), T.card = 21 ∧
      (∀ x y : Fin 42, (SimpleGraph.fromRel fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]).Adj x y → x ∈ T ∨ y ∈ T) ∧
      ∀ T' ⊆ T, (∀ x y : Fin 42, (SimpleGraph.fromRel fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]).Adj x y → x ∈ T' ∨ y ∈ T') → T ⊆ T' := by
  refine ⟨Finset.univ.filter (fun i : Fin 42 => i.val < 21), ?_, ?_, ?_⟩
  · decide
  · intro x y hxy
    rw [SimpleGraph.fromRel_adj] at hxy
    rcases hxy.2 with h | h
    · left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h.1
    · right
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h.1
  · intro T' hsub hcov t ht
    have hlt : t.val < 21 := by simpa using ht
    let u : Fin 42 := ⟨t.val + 21, by omega⟩
    have hu : u ∉ T' := by
      intro hmem
      have h2 : u.val < 21 := by simpa using hsub hmem
      simp only [u] at h2
      omega
    have hne : t ≠ u := by
      intro h
      have hv : (t : ℕ) = (u : ℕ) := by rw [h]
      have hu2 : (u : ℕ) = t.val + 21 := rfl
      omega
    have hr : (fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]) t u := by
      refine ⟨hlt, ?_, ?_⟩
      · have hu2 : (u : ℕ) = t.val + 21 := rfl
        omega
      · have hu2 : (u : ℕ) = t.val + 21 := rfl
        rw [hu2]
        have hsum : t.val + 21 + 21 - t.val = 42 := by omega
        rw [hsum]
        decide
    have hadj : (SimpleGraph.fromRel fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]).Adj t u := by
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl hr⟩
    rcases hcov t u hadj with h | h
    · exact h
    · exact absurd h hu
