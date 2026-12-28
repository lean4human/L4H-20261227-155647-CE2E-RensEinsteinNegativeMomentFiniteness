import RowBound

namespace Rens
open Finset

lemma schur {ι : Type*} [Fintype ι] (w y : ι → ℝ) (K : ι → ι → ℝ)
    (hw : ∀ i, 0 < w i) (hk : ∀ i j, 0 ≤ K i j) (symm : ∀ i j, K i j = K j i)
    (C : ℝ) (rows : ∀ i, (∑ j, K i j / w j) ≤ C) :
    (∑ i, ∑ j, K i j * y i * y j) ≤ (∑ i, w i * (y i)^2) * C := by
  let F := fun i j => (w i * (y i)^2) * (K i j / w j)
  have bound (i j : ι) : 2 * (K i j * y i * y j) ≤ F i j + F j i := by
    unfold F
    rw [symm j i]
    have hi := hw i
    have hj := hw j
    field_simp
    nlinarith only [mul_nonneg (hk i j) (sq_nonneg (w i * y i - w j * y j))]
  have h : 2 * (∑ i, ∑ j, K i j * y i * y j) ≤ (∑ i, ∑ j, F i j) + ∑ i, ∑ j, F j i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => bound i j
  have rev : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := sum_comm
  rw [rev] at h
  refine le_trans (show (∑ i, ∑ j, K i j * y i * y j) ≤ ∑ i, ∑ j, F i j by linarith) ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  unfold F
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (rows i) (mul_nonneg (hw i).le (sq_nonneg _))

lemma form {a v : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : a < 1)
    {N : ℕ} (y : Fin N → ℝ) (hy : rensNormSquared y = 1) :
    rensRayleighForm v y ≤ 6 * total a * v^a := by
  let w : Fin N → ℝ := fun i => 2 * (i.val : ℝ) + 1
  have nn (i j : Fin N) : 0 ≤ rensPairing v i j := by
    unfold rensPairing
    refine add_nonneg ?_ (posTransfer _ _)
    split
    · exact le_rfl
    · exact posTransfer _ _
  have sym (i j : Fin N) : rensPairing v i j = rensPairing v j i := by
    unfold rensPairing
    by_cases hij : i = j
    · subst j
      rfl
    · rw [ite_eq_right hij,ite_eq_right (Ne.symm hij),max_comm,min_comm,Nat.add_comm i.val j.val]
  have b := schur w y (rensPairing v) (by intro i; unfold w; positivity)
    nn sym _ (row hv ha hb)
  change (∑ i, w i * (y i)^2) = 1 at hy
  rw [hy,one_mul] at b
  unfold rensRayleighForm
  refine le_trans (sub_le_self _ ?_) b
  exact sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (by norm_num) (sum_nonneg fun j _ => posTransfer _ _)) (sq_nonneg _)
end Rens
