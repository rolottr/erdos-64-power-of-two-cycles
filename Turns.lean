import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card

/-! A local interval criterion for power-of-two cycles in linked blocks. -/
namespace Erdos64.Turns

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {color : V → I}

/-- Omit the terminal vertex so two consecutive pieces can have disjoint color sets. -/
def Window (G : SimpleGraph V) (color : V → I) (allowed : I → Prop)
    (u v : V) (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n ≤ b → ∃ p : G.Walk u v, p.length = n ∧
    p.support.dropLast.Nodup ∧ ∀ z ∈ p.support.dropLast, allowed (color z)

variable {A B C : I → Prop} {u v w : V} {a b d e : ℕ}

theorem Window.append (P : Window G color A u v a b) (Q : Window G color B v w d e)
    (hab : a ≤ b) (hde : d ≤ e) (sep : ∀ i, A i → B i → False)
    (left : ∀ i, A i → C i) (right : ∀ i, B i → C i) :
    Window G color C u w (a + d) (b + e) := by
  intro n hn hm
  obtain ⟨p, hp, np, sp⟩ := P (min b (n - d)) (by omega) (by omega)
  obtain ⟨q, hq, nq, sq⟩ := Q (n - min b (n - d)) (by omega) (by omega)
  refine ⟨p.append q, by rw [Walk.length_append, hp, hq]; omega, ?_⟩
  rw [Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil q.support_ne_nil]
  refine ⟨List.nodup_append'.mpr ⟨np, nq, ?_⟩, ?_⟩
  · intro z hz hz'
    exact sep _ (sp z hz) (sq z hz')
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact left _ (sp z h)
    · exact right _ (sq z h)

theorem Window.empty : Window G color A v v 0 0 := by
  intro n _ hn
  exact ⟨.nil, by simpa using Nat.eq_zero_of_le_zero hn |>.symm, by simp⟩

/-- The ceiling power of two lies in every integer interval [a,2a-1]. -/
theorem Window.close (P : Window G color A v v a b) (ha : 4 ≤ a) (hb : 2*a ≤ b+1) :
    ∃ (k : ℕ) (x : V) (p : G.Walk x x), k ≥ 2 ∧ p.IsCycle ∧ p.length = 2^k := by
  let k := (Nat.log 2 (a - 1)).succ
  have lo : a ≤ 2^k := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a - 1)
    dsimp [k]
    omega
  have hi : 2^k ≤ b := by
    have := Nat.pow_log_le_self 2 (show a - 1 ≠ 0 by omega)
    dsimp [k]
    rw [pow_succ]
    omega
  obtain ⟨p, len, nd, _⟩ := P _ lo hi
  refine ⟨k, v, p, ?_, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, len⟩
  · by_contra! h
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    omega
  · have hn : ¬ p.Nil := fun h => by have := Walk.length_eq_zero_iff.mpr h; omega
    rw [Walk.isPath_def, p.support_tail_of_not_nil hn]
    exact p.tail_support_perm_dropLast_support.nodup_iff.mpr nd

/-- Enter i from j and exit towards k. One connector is included in the length. -/
def Turn (G : SimpleGraph V) (color : V → I) (port : I → I → V)
    (i j k : I) (loss : ℕ) : Prop :=
  ∃ a b : ℕ, 2 ≤ a ∧ 2*a ≤ b + loss ∧
    Window G color (· = i) (port i j) (port k i) a b

/-- For every previously visited block x, remember its successor y and the interval
from the entry of y to the current entry. The open part excludes x itself. -/
def Prefix (G : SimpleGraph V) (color : V → I) (base : SimpleGraph I)
    (port : I → I → V) (S : Finset I) (prev cur : I) : Prop :=
  ∀ x ∈ S, ∃ y, base.Adj x y ∧ (y ∈ S ∨ y = cur) ∧ (y = cur → x = prev) ∧
    ∃ a b : ℕ, 2*a ≤ b ∧ Window G color (fun z => z ∈ S ∧ z ≠ x)
      (port y x) (port cur prev) a b

/-- At each entry, one other exit admits [a,2a] and every other exit admits
[a,2a-1] for some a ≥ 2 depending on the turn. No restriction on edges outside
the specified windows is needed. -/
theorem powerCycle_of_turns [Fintype I] (base : SimpleGraph I)
    (port : I → I → V) (edge : ∃ i j, base.Adj i j)
    (weak : ∀ i j k, base.Adj i j → base.Adj i k → j ≠ k → Turn G color port i j k 1)
    (strong : ∀ i j, base.Adj i j → ∃ k, base.Adj i k ∧ j ≠ k ∧ Turn G color port i j k 0) :
    ∃ (k : ℕ) (x : V) (p : G.Walk x x), k ≥ 2 ∧ p.IsCycle ∧ p.length = 2^k := by
  classical
  suffices go : ∀ n : ℕ, ∀ (S : Finset I) (prev cur : I),
      Fintype.card I < S.card + n → cur ∉ S → base.Adj cur prev →
      Prefix G color base port S prev cur →
      ∃ (k : ℕ) (x : V) (p : G.Walk x x), k ≥ 2 ∧ p.IsCycle ∧ p.length = 2^k by
    obtain ⟨i, j, h⟩ := edge
    apply go (Fintype.card I + 1) {i} i j (by omega) (by simpa using h.ne.symm) h.symm
    intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨j, h, Or.inr rfl, fun _ => rfl, 0, 0, by decide, Window.empty⟩
  intro n
  induction n with
  | zero =>
    intro S _ _ bound
    have := S.card_le_univ
    omega
  | succ n ih =>
    intro S prev cur bound fresh link hist
    obtain ⟨k, ck, pk, a, b, ha, hb, step⟩ := strong cur prev link
    by_cases hk : k ∈ S
    · obtain ⟨y, ky, _, hy, d, e, hd, rest⟩ := hist k hk
      have ne : cur ≠ y := fun h => pk (hy h.symm).symm
      obtain ⟨f, g, hf, hg, close⟩ := weak k cur y ck.symm ky ne
      have r : Window G color (· ≠ k) (port y k) (port k cur) (d+a) (e+b) :=
        rest.append step (by omega) (by omega) (fun _ hz eq => fresh (eq ▸ hz.1))
          (fun _ h => h.2) (fun _ eq => eq ▸ ck.ne)
      have t : Window G color (fun _ => True) (port y k) (port y k)
          (d+a+f) (e+b+g) :=
        r.append close (by omega) (by omega) (fun _ h => h)
          (fun _ _ => trivial) (fun _ _ => trivial)
      exact t.close (by omega) (by omega)
    · apply ih (insert cur S) cur k (by rw [Finset.card_insert_of_notMem fresh]; omega)
        (by simp [hk, ck.ne.symm]) ck.symm
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | inside
      · exact ⟨k, ck, Or.inr rfl, fun _ => rfl, 0, 0, by decide, Window.empty⟩
      obtain ⟨y, xy, hy, _, d, e, hd, rest⟩ := hist x inside
      have mem : y ∈ insert cur S := Finset.mem_insert.mpr hy.symm
      have kn : k ∉ insert cur S := by simp [hk, ck.ne.symm]
      refine ⟨y, xy, Or.inl mem, fun h => (kn (h ▸ mem)).elim, d+a, e+b, by omega, ?_⟩
      apply rest.append step (by omega) (by omega)
      · exact fun _ hz eq => fresh (eq ▸ hz.1)
      · exact fun z hz => ⟨Finset.mem_insert_of_mem hz.1, hz.2⟩
      · rintro _ rfl
        exact ⟨Finset.mem_insert_self .., fun eq => fresh (eq.symm ▸ inside)⟩

end Erdos64.Turns
