import DomainGuard

open MoserWorm Set MeasureTheory Complex Metric
open scoped ENNReal BigOperators
noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- Perturb a nonnegative barycentric representation of zero along two edges. -/
private theorem centroidPerturb {K : Set ℂ} (hK : Convex ℝ K) (v : Fin 4 → ℂ)
    (hv : ∀ i, v i ∈ K) {s a b : ℝ}
    (hs : 0 ≤ 1-3*s) (hb : |a|+|b| ≤ s)
    (hc : s • v 0+s • v 1+s • v 2+(1-3*s) • v 3=0) :
    a • (v 1-v 0)+b • (v 2-v 0) ∈ K := by
  have hw (i : Fin 4) : 0 ≤ (![s-a-b,s+a,s+b,1-3*s] : Fin 4 → ℝ) i := by
    fin_cases i
    · change 0 ≤ s-a-b
      linarith [le_abs_self a,le_abs_self b]
    · change 0 ≤ s+a
      linarith [neg_le_abs a,abs_nonneg b]
    · change 0 ≤ s+b
      linarith [neg_le_abs b,abs_nonneg a]
    · exact hs
  have ha : a • (v 1-v 0)+b • (v 2-v 0) ∈ convexHull ℝ (range v) := by
    apply mem_convexHull_of_exists_fintype ![s-a-b,s+a,s+b,1-3*s] v hw
    · simp [Fin.sum_univ_succ]
      ring
    · exact mem_range_self
    · simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      change (s-a-b) • v 0 + ((s+a) • v 1 + ((s+b) • v 2 + (1-3*s) • v 3)) =
        a • (v 1-v 0)+b • (v 2-v 0)
      have hreal := congrArg Complex.re hc
      have himag := congrArg Complex.im hc
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.smul_re, Complex.smul_im, Complex.zero_re, Complex.zero_im, smul_eq_mul,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero] at * <;> linarith
  exact convexHull_min (by rintro _ ⟨i,rfl⟩; exact hv i) hK ha

/-- A certified two-edge basis around a centered body contains a closed disk. -/
private theorem disk_of_basis {K : Set ℂ} (hK : Convex ℝ K) (v : Fin 4 → ℂ)
    (hv : ∀ i, v i ∈ K) {s r d e f D E F : ℝ}
    (hs : 0 ≤ 1-3*s) (hr : 0 ≤ r)
    (hc : s • v 0+s • v 1+s • v 2+(1-3*s) • v 3=0)
    (h1 : v 1-v 0=⟨d,0⟩) (h2 : v 2-v 0=⟨e,f⟩)
    (hD : 0 < D) (hd : D ≤ d) (he : |e| ≤ E) (hF : 0 < F) (hf : F ≤ f)
    (hbudget : (r+(r/F)*E)/D+r/F ≤ s) : closedBall (0:ℂ) r ⊆ K := by
  intro z hz
  have hn : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
  have hzr := (Complex.abs_re_le_norm z).trans hn
  have hzi := (Complex.abs_im_le_norm z).trans hn
  have hd0 := hD.trans_le hd
  have hf0 := hF.trans_le hf
  let b := z.im/f
  let a := (z.re-b*e)/d
  have hb : |b| ≤ r/F := by
    dsimp [b]
    rw [abs_div, abs_of_pos hf0]
    exact (div_le_div_of_nonneg_right hzi hf0.le).trans
      (div_le_div_of_nonneg_left hr hF hf)
  have hp : |b*e| ≤ (r/F)*E := by
    rw [abs_mul]
    exact mul_le_mul hb he (abs_nonneg _) (div_nonneg hr hF.le)
  have haft : |z.re-b*e| ≤ r+(r/F)*E :=
    (abs_sub _ _).trans (add_le_add hzr hp)
  have ha : |a| ≤ (r+(r/F)*E)/D := by
    dsimp [a]
    rw [abs_div, abs_of_pos hd0]
    apply (div_le_div_of_nonneg_right haft hd0.le).trans
    exact div_le_div_of_nonneg_left ((abs_nonneg _).trans haft) hD hd
  have heq : a • (v 1-v 0)+b • (v 2-v 0)=z := by
    rw [h1,h2]
    have hA : a*d=z.re-b*e := div_mul_cancel₀ _ hd0.ne'
    have hB : b*f=z.im := div_mul_cancel₀ _ hf0.ne'
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        mul_zero, zero_add] <;> linarith
  rw [← heq]
  exact centroidPerturb hK v hv hs ((add_le_add ha hb).trans hbudget) hc

private theorem disk_template_zero : ∀ i : Fin 3,
    closedBall (0:ℂ) (1/100:ℝ) ⊆ convexHull ℝ (vertexSet i) := by
  intro i
  fin_cases i
  · let v : Fin 4 → ℂ := ![⟨-(1/4),-(Real.sqrt 3/12)⟩,
      ⟨1/4,-(Real.sqrt 3/12)⟩,⟨0,Real.sqrt 3/6⟩,0]
    -- With zero fourth weight, taking a repeated real vertex makes the hull hypothesis direct.
    let vv : Fin 4 → ℂ := ![v 0,v 1,v 2,v 0]
    refine disk_of_basis (convex_convexHull ℝ _) vv (s:=1/3) (D:=1/2) (E:=1/4) (F:=1/4)
      (d:=1/2) (e:=1/4) (f:=Real.sqrt 3/4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro k
      apply subset_convexHull ℝ _
      fin_cases k <;> simp [vv,v,vertexSet,vertices,vertsT]
    · norm_num
    · norm_num
    · apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
        Complex.zero_re,Complex.zero_im,smul_eq_mul] <;> simp [vv,v] <;> ring
    · apply Complex.ext <;> simp [vv,v] <;> ring
    · apply Complex.ext <;> simp [vv,v] <;> ring
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have hh : (1:ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    · norm_num
  · let c := Real.cos (11*Real.pi/24)
    let s := Real.sin (11*Real.pi/24)
    let c2 := Real.cos (11*Real.pi/12)
    let s2 := Real.sin (11*Real.pi/12)
    let v : Fin 4 → ℂ := ![⟨-(3+2*c+c2)/12,-(2*s+s2)/12⟩,
      ⟨(1-2*c-c2)/12,-(2*s+s2)/12⟩,⟨(1+2*c-c2)/12,(2*s-s2)/12⟩,
      ⟨(1+2*c+3*c2)/12,(2*s+3*s2)/12⟩]
    have hsin : (1/2:ℝ) ≤ s := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hcos := abs_le.mp (Real.abs_cos_le_one (11*Real.pi/24))
    refine disk_of_basis (convex_convexHull ℝ _) v (s:=1/4) (D:=1/3) (E:=2/3) (F:=1/6)
      (d:=1/3) (e:=(1+c)/3) (f:=s/3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro k
      apply subset_convexHull ℝ _
      fin_cases k <;> simp [v,c,s,c2,s2,vertexSet,vertices,vertsU]
    · norm_num
    · norm_num
    · apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
        Complex.zero_re,Complex.zero_im,smul_eq_mul] <;> simp [v] <;> ring
    · apply Complex.ext <;> simp [v] <;> ring
    · apply Complex.ext <;> simp [v] <;> ring
    · norm_num
    · norm_num
    · apply abs_le.mpr
      change -(2/3:ℝ) ≤ (1+c)/3 ∧ (1+c)/3 ≤ 2/3
      constructor <;> linarith [hcos.1,hcos.2]
    · norm_num
    · linarith
    · norm_num
  · let v : Fin 4 → ℂ := ![⟨-(7/16),0⟩,⟨7/16,0⟩,⟨-(49/128),crownY⟩,⟨49/128,-crownY⟩]
    refine disk_of_basis (convex_convexHull ℝ _) v (s:=1/4) (D:=7/8) (E:=7/128) (F:=1/12)
      (d:=7/8) (e:=7/128) (f:=crownY) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro k
      apply subset_convexHull ℝ _
      fin_cases k <;> simp [v,vertexSet,vertices,vertsC]
    · norm_num
    · norm_num
    · apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
        Complex.zero_re,Complex.zero_im,smul_eq_mul] <;> simp [v] <;> ring
    · apply Complex.ext <;> simp [v] <;> norm_num
    · apply Complex.ext <;> simp [v] <;> norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have h : (1024/12:ℝ) ≤ Real.sqrt 8745 := Real.le_sqrt_of_sq_le (by norm_num)
      unfold crownY
      linarith
    · norm_num

private theorem place_convexHull_subset (p : Placement) (i : Fin 3) :
    convexHull ℝ (vertexSet i) ⊆ {z | placeVertex p i z ∈ placementHull p} := by
  apply convexHull_min (fun _ h => placeVertex_mem_placementHull p i h)
  intro x hx y hy a b ha hb hab
  have h := placementHull_convex p hx hy ha hb hab
  have he : placeVertex p i (a • x+b • y) = a • placeVertex p i x+b • placeVertex p i y := by
    unfold placeVertex
    apply Complex.ext <;>
      simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.smul_re,
        Complex.smul_im,smul_eq_mul] <;>
      first | linear_combination -(p.translation i).re * hab | linear_combination -(p.translation i).im * hab
  change placeVertex p i (a • x+b • y) ∈ placementHull p
  rw [he]
  exact h

/-- Every actual placed body contains the radius 1/100 disk about its center. -/
theorem placedCenterDisk (p : Placement) (i : Fin 3) :
    closedBall (p.translation i) (1/100:ℝ) ⊆ placementHull p := by
  intro z hz
  let u := Complex.exp (p.angle i * Complex.I)
  let y := u⁻¹*(z-p.translation i)
  have hn : ‖u‖=1 := by simp [u]
  have hu : u≠0 := Complex.exp_ne_zero _
  have hnorm : ‖y‖≤(1/100:ℝ) := by
    rw [show ‖y‖=‖u‖⁻¹*‖z-p.translation i‖ by simp [y], hn, inv_one, one_mul]
    simpa [mem_closedBall,dist_eq_norm] using hz
  have hy : y ∈ closedBall (0:ℂ) (1/100:ℝ) := by
    simpa [mem_closedBall,dist_zero_right] using hnorm
  have hm := place_convexHull_subset p i (disk_template_zero i hy)
  have he : placeVertex p i y=z := by
    change u*(u⁻¹*(z-p.translation i))+p.translation i=z
    rw [← mul_assoc,mul_inv_cancel₀ hu,one_mul,sub_add_cancel]
  change placeVertex p i y ∈ placementHull p at hm
  rwa [he] at hm

theorem placement_domain_guard_unconditional {K : Set ℂ} (hK : Convex ℝ K) (p : Placement)
    (hsub : placementHull p ⊆ K)
    (hvol : volume K ≤ ENNReal.ofReal (241/1000 : ℝ)) (i : Fin 3) :
    |(p.translation i).re| < (603894/1000000 : ℝ) ∧
      |(p.translation i).im| < (478/1000 : ℝ) :=
  placement_domain_guard hK p hsub hvol (fun j => (placedCenterDisk p j).trans hsub) i

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.placedCenterDisk
#print axioms MoserWorm.GlobalStrict.Four.placement_domain_guard_unconditional


