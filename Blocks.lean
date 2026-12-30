import Turns
import Mathlib.Tactic.FinCases

/-! Explicit mixed replacements. Vertex numbering follows the edge sets below.
The two copies in H15 occupy 0..6 and 7..13, with 14 on their second link. -/
namespace Erdos64.Turns

open SimpleGraph

inductive Kind where
  | seven | eight | fifteen

open Kind

def size : Kind → ℕ
  | seven => 7
  | eight => 8
  | fifteen => 15

def links : Kind → List (ℕ × ℕ)
  | seven => [(0,5),(0,6),(1,3),(1,5),(2,4),(2,6),(3,4),(3,5),(4,6)]
  | eight => [(0,4),(0,7),(1,6),(1,7),(2,3),(2,5),(3,5),(3,7),(4,5),(4,6),(5,6)]
  | fifteen => [(0,5),(0,6),(1,3),(1,5),(2,4),(2,6),(3,4),(3,5),(4,6),
                (7,12),(7,13),(8,10),(8,12),(9,11),(9,13),(10,11),(10,12),(11,13),
                (1,8),(2,14),(9,14)]

def site : Kind → Fin 3 → ℕ
  | fifteen, i => if i = 0 then 14 else if i = 1 then 0 else 7
  | _, i => i.val

def lower : Kind → Fin 3 → Fin 3 → ℕ
  | seven, i, j => if i = 0 ∨ j = 0 then 3 else 4
  | eight, i, j => if i = 2 ∨ j = 2 then 4 else 3
  | fifteen, i, j => if i = 0 ∨ j = 0 then 4 else 6

def Internal (b : Kind) (x y : ℕ) : Prop :=
  (x,y) ∈ links b ∨ (y,x) ∈ links b

instance (b : Kind) : DecidableRel (Internal b) := fun x y => by
  unfold Internal
  infer_instance

/-- Each row contains an internal path for each possible number of vertices
starting at the lower endpoint. Opposite directions use reversed rows. -/
private def rows : Kind → ℕ → ℕ → List (List ℕ)
  | seven, 0, 1 =>
    [[0,5,1],
     [0,5,3,1],
     [0,6,4,3,1],
     [0,6,4,3,5,1],
     [0,6,2,4,3,5,1]]
  | seven, 0, 2 =>
    [[0,6,2],
     [0,6,4,2],
     [0,5,3,4,2],
     [0,5,3,4,6,2],
     [0,5,1,3,4,6,2]]
  | seven, 1, 2 =>
    [[1,3,4,2],
     [1,5,3,4,2],
     [1,5,3,4,6,2],
     [1,3,5,0,6,4,2]]
  | eight, 0, 1 =>
    [[0,7,1],
     [0,4,6,1],
     [0,4,5,6,1],
     [0,7,3,5,6,1],
     [0,7,3,5,4,6,1],
     [0,7,3,2,5,4,6,1]]
  | eight, 0, 2 =>
    [[0,7,3,2],
     [0,7,3,5,2],
     [0,7,1,6,5,2],
     [0,7,1,6,5,3,2],
     [0,7,1,6,4,5,3,2]]
  | eight, 1, 2 =>
    [[1,7,3,2],
     [1,7,3,5,2],
     [1,7,0,4,5,2],
     [1,7,0,4,6,5,2],
     [1,7,0,4,6,5,3,2]]
  | fifteen, 0, 1 =>
    [[14,2,6,0],
     [14,2,4,6,0],
     [14,2,4,3,5,0],
     [14,2,6,4,3,5,0],
     [14,9,11,10,8,1,5,0],
     [14,9,13,11,10,8,1,5,0],
     [14,9,13,11,10,12,8,1,5,0],
     [14,9,13,11,10,12,8,1,3,5,0],
     [14,9,13,11,10,12,8,1,3,4,6,0],
     [14,9,13,11,10,12,8,1,5,3,4,6,0],
     [14,9,13,11,10,12,8,1,5,3,4,2,6,0],
     [14,9,11,13,7,12,10,8,1,5,3,4,2,6,0]]
  | fifteen, 0, 2 =>
    [[14,9,13,7],
     [14,9,11,13,7],
     [14,9,11,10,12,7],
     [14,9,13,11,10,12,7],
     [14,9,13,11,10,8,12,7],
     [14,2,6,4,3,1,8,12,7],
     [14,2,6,4,3,5,1,8,12,7],
     [14,2,6,4,3,5,1,8,10,12,7],
     [14,2,6,4,3,5,1,8,10,11,13,7],
     [14,2,6,4,3,5,1,8,12,10,11,13,7],
     [14,2,6,4,3,5,1,8,12,10,11,9,13,7],
     [14,2,4,6,0,5,3,1,8,12,10,11,9,13,7]]
  | fifteen, 1, 2 =>
    [[0,5,1,8,12,7],
     [0,6,2,14,9,13,7],
     [0,6,4,3,1,8,12,7],
     [0,6,4,3,5,1,8,12,7],
     [0,6,4,3,5,1,8,10,12,7],
     [0,6,4,3,5,1,8,10,11,13,7],
     [0,6,4,3,5,1,8,12,10,11,13,7],
     [0,6,4,3,5,1,8,12,10,11,9,13,7],
     [0,6,2,4,3,5,1,8,12,10,11,9,13,7],
     [0,5,1,3,4,6,2,14,9,13,11,10,8,12,7]]
  | _, _, _ => []

private def trace (b : Kind) (s t : Fin 3) (n : ℕ) : List ℕ :=
  let r := rows b (min s t).val (max s t).val
  let l := r[n - lower b s t]?.getD []
  if s < t then l else l.reverse

private def Valid (b : Kind) (s t : Fin 3) (n : ℕ) (l : List ℕ) : Prop :=
  l.length = n ∧ l.head? = some (site b s) ∧ l.getLast? = some (site b t) ∧
  l.Nodup ∧ (∀ x ∈ l, x < size b) ∧ l.IsChain (Internal b)

private instance (b : Kind) (s t : Fin 3) (n : ℕ) (l : List ℕ) :
    Decidable (Valid b s t n l) := by
  unfold Valid
  infer_instance

set_option maxHeartbeats 1500000 in
private theorem table (b : Kind) (s t : Fin 3) : s ≠ t →
    ∀ n : Fin 16, lower b s t ≤ n.val → n.val ≤ size b →
    Valid b s t n.val (trace b s t n.val) := by
  cases b <;> fin_cases s <;> fin_cases t <;> decide

variable {V I : Type*} {G : SimpleGraph V} {base : SimpleGraph I}

private theorem fromChain {b : Kind} (node : ℕ → V)
    (edges : ∀ x y, Internal b x y → G.Adj (node x) (node y))
    {s t : ℕ} (l : List ℕ) (head : l.head? = some s)
    (last : l.getLast? = some t) (chain : l.IsChain (Internal b)) :
    ∃ p : G.Walk (node s) (node t), p.support = l.map node := by
  induction l generalizing s with
  | nil => simp at head
  | cons x l ih =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst s
    cases l with
    | nil =>
      simp at last
      subst t
      exact ⟨.nil, by simp⟩
    | cons y ys =>
      rw [List.getLast?_cons_cons] at last
      obtain ⟨e, h⟩ := List.isChain_cons_cons.mp chain
      obtain ⟨p, hp⟩ := ih (s := y) rfl last h
      exact ⟨.cons (edges _ _ e) p, by simp [hp]⟩

/-- A copy of the replacement as a subgraph is enough. Values of node outside
the indicated finite range are irrelevant. Slots number the three neighbors. -/
structure Layout (G : SimpleGraph V) (base : SimpleGraph I) where
  kind : I → Kind
  node : I → ℕ → V
  color : V → I
  owner : ∀ i x, x < size (kind i) → color (node i x) = i
  inj : ∀ i x y, x < size (kind i) → y < size (kind i) → node i x = node i y → x = y
  edges : ∀ i x y, Internal (kind i) x y → G.Adj (node i x) (node i y)
  slot : I → I → Fin 3
  distinct : ∀ i j k, base.Adj i j → base.Adj i k → j ≠ k → slot i j ≠ slot i k
  onto : ∀ i r, ∃ j, base.Adj i j ∧ slot i j = r
  connect : ∀ i j, base.Adj i j →
    G.Adj (node i (site (kind i) (slot i j))) (node j (site (kind j) (slot j i)))

namespace Layout
variable (L : Layout G base)

def port (i j : I) := L.node i (site (L.kind i) (L.slot i j))

theorem window {i j k : I} (ij : base.Adj i j) (ik : base.Adj i k) (jk : j ≠ k) :
    Window G L.color (· = i) (L.port i j) (L.port k i)
      (lower (L.kind i) (L.slot i j) (L.slot i k)) (size (L.kind i)) := by
  unfold port
  intro n hn hm
  have bound : size (L.kind i) < 16 := by cases L.kind i <;> decide
  obtain ⟨len, head, last, nd, small, chain⟩ :=
    table _ _ _ (L.distinct i j k ij ik jk) ⟨n, by omega⟩ hn hm
  obtain ⟨p, hp⟩ := fromChain (L.node i) (L.edges i) _ head last chain
  refine ⟨p.concat (L.connect i k ik), ?_, ?_⟩
  · rw [Walk.length_concat, ← Walk.length_support, hp, List.length_map]
    exact len
  · rw [Walk.support_concat, List.dropLast_concat, hp]
    refine ⟨nd.map_on (fun x hx y hy => L.inj i x y (small x hx) (small y hy)), ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact L.owner i x (small x hx)

private theorem bounds (b : Kind) (s t : Fin 3) :
    2 ≤ lower b s t ∧ 2 * lower b s t ≤ size b + 1 := by
  cases b <;> fin_cases s <;> fin_cases t <;> decide

private theorem broad (b : Kind) (s : Fin 3) :
    ∃ t : Fin 3, s ≠ t ∧ 2 * lower b s t ≤ size b := by
  cases b <;> fin_cases s <;> decide

/-- Every mixed H7, H8* and H15 replacement on any finite nonempty simple
cubic base, in any orientation, forces a power-of-two cycle. -/
theorem powerCycle [Fintype I] [Nonempty I] (L : Layout G base) :
    ∃ (k : ℕ) (x : V) (p : G.Walk x x), k ≥ 2 ∧ p.IsCycle ∧ p.length = 2^k := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j, ij, _⟩ := L.onto i 0
  apply powerCycle_of_turns (color := L.color) base L.port ⟨i, j, ij⟩
  · intro x y z xy xz yz
    have h := bounds (L.kind x) (L.slot x y) (L.slot x z)
    exact ⟨_, _, h.1, h.2, L.window xy xz yz⟩
  · intro x y xy
    obtain ⟨t, ne, h⟩ := broad (L.kind x) (L.slot x y)
    obtain ⟨z, xz, rfl⟩ := L.onto x t
    have yz : y ≠ z := fun e => ne (congrArg (L.slot x) e)
    exact ⟨z, xz, yz, _, _, (bounds ..).1, h, L.window xy xz yz⟩

end Layout
end Erdos64.Turns
