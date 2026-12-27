import Target
import Quadratic

open Rens
theorem wishpool_solution : wishpool_target_prop := by
  intro ν lo hi
  let a := ν + 1
  have ha : 0 < a := by unfold a; linarith
  have hb : a < 1 := by unfold a; linarith
  refine ⟨6 * total a, ?_⟩
  rintro r ⟨v,rfl⟩
  change rensEinsteinTop v.val / v.val^a ≤ 6 * total a
  rw [div_le_iff₀ (Real.rpow_pos_of_pos v.property a)]
  apply csSup_le
  · refine ⟨_,1,(fun _ => 1),?_,rfl⟩
    simp [rensNormSquared]
  · rintro _ ⟨N,y,hy,rfl⟩
    exact form v.property ha hb y hy
