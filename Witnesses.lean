import Blocks
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Erdos64.Turns

open SimpleGraph

private def rank (i j : Fin 4) : Fin 3 :=
  ⟨(if j < i then j.val else j.val - 1) % 3, Nat.mod_lt _ (by decide)⟩

private theorem rank_inj : ∀ i j k, j ≠ i → k ≠ i → j ≠ k → rank i j ≠ rank i k := by
  decide

private theorem rank_onto : ∀ i t, ∃ j, i ≠ j ∧ rank i j = t := by
  decide

/-- K4 as base, in a complete supergraph. Every choice of the four blocks
satisfies all hypotheses simultaneously. -/
theorem witness (f : Fin 4 → Kind) :
    Nonempty (Layout (⊤ : SimpleGraph (Fin 4 × Fin 15)) (⊤ : SimpleGraph (Fin 4))) := by
  have bound : ∀ i, size (f i) ≤ 15 := by intro i; cases f i <;> decide
  have sep (b : Kind) : ∀ x y, Internal b x y → x < size b ∧ y < size b ∧ x ≠ y := by
    have allLinks : ∀ a ∈ links b, a.1 < size b ∧ a.2 < size b ∧ a.1 ≠ a.2 := by
      cases b <;> decide
    intro x y h
    rcases h with h | h
    · exact allLinks _ h
    · obtain ⟨hy, hx, ne⟩ := allLinks _ h
      exact ⟨hx, hy, Ne.symm ne⟩
  let node := fun (i : Fin 4) (x : ℕ) => (i, (⟨x % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15))
  have inj (i : Fin 4) (x y : ℕ) (hx : x < size (f i)) (hy : y < size (f i))
      (eq : node i x = node i y) : x = y := by
    have := congrArg (fun z => z.2.val) eq
    change x % 15 = y % 15 at this
    rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hx (bound i)),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hy (bound i))] at this
  refine ⟨⟨f, node, Prod.fst, fun _ _ _ => rfl, inj, ?_, rank, ?_, rank_onto, ?_⟩⟩
  · intro i x y h
    obtain ⟨hx, hy, ne⟩ := sep _ _ _ h
    exact fun eq => ne (inj _ _ _ hx hy eq)
  · intro i j k hij hik hjk
    exact rank_inj _ _ _ hij.ne.symm hik.ne.symm hjk
  · intro i j h
    exact fun eq => h.ne (congrArg Prod.fst eq)

example : ∃ G : SimpleGraph (Fin 4), ∃ _ : DecidableRel G.Adj, G.minDegree ≥ 3 :=
  ⟨⊤, inferInstance, by simp⟩

end Erdos64.Turns
