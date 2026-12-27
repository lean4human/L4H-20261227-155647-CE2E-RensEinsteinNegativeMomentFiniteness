import Estimate

namespace Rens
open Finset

lemma subsum {a : ℝ} (ha : 0 < a) {N : ℕ} (s : Finset (Fin N)) (f : Fin N → ℕ)
    (hf : Set.InjOn f (s : Set (Fin N))) : (∑ j ∈ s, term a (f j)) ≤ total a := by
  rw [← sum_image hf]
  exact Summable.sum_le_tsum (s.image f) (fun i _ => posTerm a i) (series ha)

lemma chunk {a v : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : a < 1)
    {N : ℕ} (s : Finset (Fin N)) (f : Fin N → ℕ)
    (hf : Set.InjOn f (s : Set (Fin N))) (hp : ∀ j ∈ s, 0 < f j) :
    (∑ j ∈ s, rensTransfer v (f j) / (2*(j.val : ℝ)+1)) ≤ v^a * (total a + total a) := by
  refine le_trans (sum_le_sum fun j hj => weighted hv ha hb j.val (f j) (hp j hj)) ?_
  rw [← mul_sum, sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (subsum ha s f hf)
    (subsum ha s (fun j => j.val + 1) (fun _ _ _ _ h => Fin.ext (Nat.succ.inj h)))

lemma row {a v : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : a < 1)
    {N : ℕ} (i : Fin N) :
    (∑ j : Fin N, rensPairing v i j / (2*(j.val : ℝ)+1)) ≤ 6 * total a * v^a := by
  let L := univ.filter fun j : Fin N => j.val < i.val
  let R := univ.filter fun j : Fin N => i.val < j.val
  have left := chunk hv ha hb L (fun j => i.val - j.val) (by
    intro x hx y hy eq
    have h := (mem_filter.mp hx).2
    have t := (mem_filter.mp hy).2
    dsimp at eq
    omega) (by
    intro j hj
    exact Nat.sub_pos_of_lt (mem_filter.mp hj).2)
  have right := chunk hv ha hb R (fun j => j.val - i.val) (by
    intro x hx y hy eq
    have h := (mem_filter.mp hx).2
    have t := (mem_filter.mp hy).2
    dsimp at eq
    omega) (by
    intro j hj
    exact Nat.sub_pos_of_lt (mem_filter.mp hj).2)
  have diag := chunk hv ha hb univ (fun j : Fin N => i.val + j.val + 1)
    (by intro x _ y _ eq; dsimp at eq; omega) (by intro j _; exact Nat.succ_pos _)
  refine le_trans ?_ ((add_le_add (add_le_add left right) diag).trans (le_of_eq (by ring)))
  apply le_of_eq
  unfold L R
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j.val i.val with h|h|h
  · simp [rensPairing, show i ≠ j by omega, h, not_lt.mpr h.le,
      max_eq_left h.le,min_eq_right h.le,add_div]
  · have e : j = i := Fin.ext h
    subst j
    simp [rensPairing]
  · simp [rensPairing, show i ≠ j by omega, h, not_lt.mpr h.le,
      max_eq_right h.le,min_eq_left h.le,add_div]
end Rens
