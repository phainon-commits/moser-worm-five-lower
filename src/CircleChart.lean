import NormalizeFive
open Complex MoserWorm
namespace FifthStrict.CircleChart

noncomputable def unitParam (t : ℝ) : ℂ :=
  ⟨(1-t^2)/(1+t^2), 2*t/(1+t^2)⟩
noncomputable def turn (k : Fin 4) : ℂ := ![1,Complex.I,-1,-Complex.I] k
noncomputable def flip (h : Bool) (z : ℂ) : ℂ := if h then (starRingEnd ℂ) z else z

theorem first_quarter (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : p^2+q^2=1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (⟨p,q⟩ : ℂ) = unitParam t := by
  have hp1 : 0 < 1+p := by linarith
  have q1 : q ≤ 1 := by nlinarith [sq_nonneg p, sq_nonneg (q-1)]
  let t := q/(1+p)
  have t0 : 0 ≤ t := div_nonneg hq hp1.le
  have t1 : t ≤ 1 := (div_le_one hp1).2 (by linarith)
  have hs : t^2 = (1-p)/(1+p) := by
    dsimp [t]
    field_simp
    nlinarith
  have hadd : 1+t^2=2/(1+p) := by rw [hs]; field_simp; ring
  have hsub : 1-t^2=2*p/(1+p) := by rw [hs]; field_simp; ring
  refine ⟨t,t0,t1,?_⟩
  apply Complex.ext
  · change p = (1-t^2)/(1+t^2)
    rw [hsub,hadd]
    field_simp
  · change q = 2*t/(1+t^2)
    rw [hadd]
    dsimp [t]
    field_simp

theorem all_units (a : ℂ) (ha : ‖a‖=1) :
    ∃ (k : Fin 4) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ a = unitParam t * turn k := by
  have hh : a.re^2+a.im^2=1 := by
    have s := Complex.normSq_eq_norm_sq a
    rw [ha] at s
    simp only [Complex.normSq_apply,pow_two] at s ⊢
    linarith
  by_cases hr : 0 ≤ a.re
  · by_cases hi : 0 ≤ a.im
    · obtain ⟨t,t0,t1,e⟩ := first_quarter _ _ hr hi hh
      exact ⟨0,t,t0,t1,by simpa [turn] using e⟩
    · obtain ⟨t,t0,t1,e⟩ := first_quarter (-a.im) a.re (by linarith) hr (by nlinarith)
      refine ⟨3,t,t0,t1,?_⟩
      rw [show turn 3 = -Complex.I from rfl]
      rw [← e]
      apply Complex.ext <;> norm_num [turn,Complex.mul_re,Complex.mul_im]
  · by_cases hi : 0 ≤ a.im
    · obtain ⟨t,t0,t1,e⟩ := first_quarter a.im (-a.re) hi (by linarith) (by nlinarith)
      refine ⟨1,t,t0,t1,?_⟩
      rw [← e]
      apply Complex.ext <;> norm_num [turn,Complex.mul_re,Complex.mul_im]
    · obtain ⟨t,t0,t1,e⟩ := first_quarter (-a.re) (-a.im) (by linarith) (by linarith) (by nlinarith)
      refine ⟨2,t,t0,t1,?_⟩
      rw [← e]
      apply Complex.ext <;> norm_num [turn,Complex.mul_re,Complex.mul_im,Matrix.cons_val_two]

theorem all_rigid_motions (g : ℂ ≃ᵢ ℂ) :
    ∃ (hand : Bool) (k : Fin 4) (t : ℝ) (b : ℂ), 0 ≤ t ∧ t ≤ 1 ∧
      ∀ z, g z = unitParam t * (turn k * flip hand z) + b := by
  obtain ⟨a,b,ha,hg⟩ := isometry_complex_classification g
  obtain ⟨k,t,t0,t1,he⟩ := all_units a ha
  rcases hg with h|h
  · refine ⟨false,k,t,b,t0,t1,?_⟩
    intro z
    rw [h,he,mul_assoc]; rfl
  · refine ⟨true,k,t,b,t0,t1,?_⟩
    intro z
    rw [h,he,mul_assoc]; rfl

#print axioms all_rigid_motions
end FifthStrict.CircleChart
