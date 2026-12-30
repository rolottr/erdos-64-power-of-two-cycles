import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! A single deficient vertex can be repaired by doubling with a bridge,
without changing the set of simple cycle lengths. -/
namespace Erdos64.Leaf

open SimpleGraph

universe u
variable {V : Type u} (G : SimpleGraph V)

def copies : SimpleGraph (Bool × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

def double (r : V) := copies G ⊔ edge (false, r) (true, r)

def proj : copies G →g G := ⟨Prod.snd, fun h => h.2⟩

theorem same {x y : Bool × V} (p : (copies G).Walk x y) :
    ∀ z ∈ p.support, z.1 = x.1 := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact (ih z hz).trans h.1.symm

theorem bridge (r : V) : (double G r).IsBridge s((false, r), (true, r)) := by
  apply isBridge_sup_edge.mpr
  apply IsBridge.of_not_reachable
  rintro ⟨p⟩
  exact Bool.noConfusion (same G p _ p.end_mem_support)

theorem project_cycle {x : Bool × V} {p : (copies G).Walk x x} (hp : p.IsCycle) :
    (p.map (proj G)).IsCycle := by
  have large := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  have bound : 3 ≤ (p.map (proj G)).length := by rw [Walk.length_map]; exact large
  have hn : ¬ (p.map (proj G)).Nil :=
    fun h => by have := Walk.length_eq_zero_iff.mpr h; omega
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, bound⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hn, Walk.support_map, ← List.map_tail]
  apply hp.support_nodup.map_on
  intro a ha b hb eq
  exact Prod.ext ((same G p a (List.mem_of_mem_tail ha)).trans
    (same G p b (List.mem_of_mem_tail hb)).symm) eq

/-- This covers arbitrary graphs, without a connectivity or regularity condition. -/
theorem spectrum (r : V) (n : ℕ) :
    (∃ (x : Bool × V) (p : (double G r).Walk x x), p.IsCycle ∧ p.length = n) ↔
    (∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = n) := by
  constructor
  · rintro ⟨x, p, hp, hn⟩
    have clean : ∀ e ∈ p.edges, e ∈ (copies G).edgeSet := by
      intro e he
      have mem := p.edges_subset_edgeSet he
      rw [double, edgeSet_sup, edgeSet_edge] at mem
      rcases mem with h | h
      · exact h
      · have eq : e = s((false, r), (true, r)) := h.1
        exact ((bridge G r).notMem_edges_of_isCycle hp (eq ▸ he)).elim
    refine ⟨_, _, project_cycle G (hp.transfer clean), ?_⟩
    rw [Walk.length_map, Walk.length_transfer, hn]
  · rintro ⟨x, p, hp, hn⟩
    let f : G →g double G r := ⟨Prod.mk false, fun h => Or.inl ⟨rfl, h⟩⟩
    have inj : Function.Injective f := fun _ _ h => congrArg Prod.snd h
    exact ⟨_, _, hp.map inj, (Walk.length_map f p).trans hn⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem repaired (r : V) [DecidableRel (double G r).Adj]
    (root : 2 ≤ G.degree r) (rest : ∀ x, x ≠ r → 3 ≤ G.degree x) :
    3 ≤ (double G r).minDegree := by
  classical
  let : Nonempty V := ⟨r⟩
  apply le_minDegree_of_forall_le_degree
  rintro ⟨b, x⟩
  let N := (G.neighborFinset x).image (Prod.mk b)
  have size : N.card = G.degree x :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have sub : N ⊆ (double G r).neighborFinset (b, x) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (mem_neighborFinset ..).mpr (Or.inl ⟨rfl, (mem_neighborFinset ..).mp hy⟩)
  rw [← card_neighborFinset_eq_degree]
  by_cases h : x = r
  · subst x
    have strict : N ⊂ (double G r).neighborFinset (b, r) := by
      refine ⟨sub, fun back => ?_⟩
      have hit : (!b, r) ∈ (double G r).neighborFinset (b, r) := by
        rw [mem_neighborFinset, double, sup_adj, edge_adj]
        cases b <;> simp
      obtain ⟨y, _, eq⟩ := Finset.mem_image.mp (back hit)
      cases b <;> simp at eq
    have := Finset.card_lt_card strict
    omega
  · exact (rest x h).trans (size ▸ Finset.card_le_card sub)

/-- Conditional disproof in the same universe as the leaf. The avoidance
hypothesis is the outstanding witness requirement. -/
theorem refute_of_leaf (r : V)
    (root : 2 ≤ G.degree r) (rest : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (avoid : ¬ ∃ (k : ℕ) (x : V) (p : G.Walk x x), k ≥ 2 ∧ p.IsCycle ∧ p.length = 2^k) :
    ¬ ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
        H.minDegree ≥ 3 → ∃ (k : ℕ) (v : W) (c : H.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  classical
  intro allGraphs
  obtain ⟨k, v, p, hk, hp, hn⟩ := allGraphs _ (double G r) (repaired G r root rest)
  obtain ⟨x, c, hc, he⟩ := (spectrum G r _).mp ⟨v, p, hp, hn⟩
  exact avoid ⟨k, x, c, hk, hc, he⟩

end Erdos64.Leaf
