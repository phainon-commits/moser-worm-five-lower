import Strictness
import Mathlib.Analysis.LocallyConvex.Separation
open Set Complex MoserWorm
namespace FifthStrict.CommonHull

noncomputable def pickCorner {ι : Type*} (lx ux ly uy : ι → ℝ) (a b : Bool) (i : ι) : ℂ :=
  ⟨if a then ux i else lx i, if b then uy i else ly i⟩

private theorem dual_value (f : StrongDual ℝ ℂ) (z : ℂ) : f z = z.re*f 1 + z.im*f Complex.I := by
  have h : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.smul_re, Complex.smul_im]
  calc
    f z = f (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg f h
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]

/-- Each selection of a point per rectangle contains the intersection of the
four convex hulls obtained by making the same corner choice in every rectangle. -/
theorem belongs_to_every_selection {ι : Type*} {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
    (lx ux ly uy : ι → ℝ) (v : ι → ℂ) (inside : ∀ i, v i ∈ K)
    (rx : ∀ i, (v i).re ∈ Icc (lx i) (ux i))
    (ry : ∀ i, (v i).im ∈ Icc (ly i) (uy i))
    (z : ℂ) (corners : ∀ a b, z ∈ convexHull ℝ (range (pickCorner lx ux ly uy a b))) : z ∈ K := by
  classical
  by_contra hn
  obtain ⟨f,c,below,above⟩ := geometric_hahn_banach_closed_point hc closed hn
  let a := decide (f 1 < 0)
  let b := decide (f Complex.I < 0)
  have xy (m M t s : ℝ) (h : t ∈ Icc m M) :
      (if decide (s < 0) then M else m)*s ≤ t*s := by
    by_cases hs : s < 0
    · simpa [hs] using mul_le_mul_of_nonpos_right h.2 hs.le
    · simpa [hs] using mul_le_mul_of_nonneg_right h.1 (le_of_not_gt hs)
  have all : range (pickCorner lx ux ly uy a b) ⊆ {p : ℂ | f p ≤ c} := by
    rintro _ ⟨i,rfl⟩
    refine le_trans ?_ (below (v i) (inside i)).le
    rw [dual_value f _, dual_value f (v i)]
    exact add_le_add (xy _ _ _ _ (rx i)) (xy _ _ _ _ (ry i))
  have hle := convexHull_min all (convex_halfSpace_le f.toLinearMap.isLinear c) (corners a b)
  exact (not_le_of_gt above) hle

#print axioms belongs_to_every_selection
end FifthStrict.CommonHull
