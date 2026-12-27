import Target

namespace Rens

noncomputable def term (a : ℝ) (n : ℕ) := 1 / (n : ℝ) ^ (a+1)
noncomputable def total (a : ℝ) := ∑' n : ℕ, term a n

lemma series {a : ℝ} (ha : 0 < a) : Summable (term a) :=
  Real.summable_one_div_nat_rpow.mpr (by linarith)

lemma posTerm (a : ℝ) (n : ℕ) : 0 ≤ term a n := by
  unfold term
  positivity

lemma posTransfer (v : ℝ) (n : ℕ) : 0 ≤ rensTransfer v n := by
  unfold rensTransfer
  positivity

lemma transfer {v a : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : a < 1)
    {n : ℕ} (hn : 0 < n) : rensTransfer v n ≤ v ^ a / (n : ℝ)^a := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.div_rpow hv.le h.le]
  by_cases u : v ≤ (n : ℝ)
  · calc
      _ ≤ v^2 / (n : ℝ)^2 := by
        unfold rensTransfer
        exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity)
          (le_add_of_nonneg_left (sq_nonneg v))
      _ = (v / (n : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two,div_pow]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity)
        ((div_le_one h).mpr u) (by linarith)
  · calc
      _ ≤ 1 := by
        unfold rensTransfer
        exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
      _ ≤ _ := Real.one_le_rpow ((one_le_div h).mpr (le_of_not_ge u)) ha.le

lemma weighted {v a : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : a < 1)
    (j k : ℕ) (hk : 0 < k) :
    rensTransfer v k / (2*(j : ℝ)+1) ≤ v^a * (term a k + term a (j+1)) := by
  let m := min k (j+1)
  have hm : 0 < m := lt_min hk (by omega)
  have h : 0 < (m : ℝ) := by exact_mod_cast hm
  have lo : (m : ℝ) ≤ k := by exact_mod_cast (min_le_left k (j+1))
  have hi : (m : ℝ) ≤ 2*(j : ℝ)+1 := by
    have z : (m : ℝ) ≤ (j : ℝ)+1 := by exact_mod_cast (min_le_right k (j+1))
    linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ (v^a / (m : ℝ)^a) / (m : ℝ) := by
      refine div_le_div₀ (by positivity) ?_ h hi
      exact (transfer hv ha hb hk).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow h.le lo ha.le))
    _ = v^a * term a m := by
      unfold term
      rw [Real.rpow_add h, Real.rpow_one, div_div, mul_one_div]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total k (j+1) with u|u
      · rw [show m = k from min_eq_left u]
        exact le_add_of_nonneg_right (posTerm _ _)
      · rw [show m = j+1 from min_eq_right u]
        exact le_add_of_nonneg_left (posTerm _ _)
end Rens
