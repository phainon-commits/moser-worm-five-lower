import GridWitness
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.NormNum
namespace FifthGridGeometry
open FifthStrict
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rational_triangle (u v w x : ℚ × ℚ) (a b c : ℚ)
 (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1)
 (hx : x.1=a*u.1+b*v.1+c*w.1) (hy : x.2=a*u.2+b*v.2+c*w.2)
 (hu : toPlane u ∈ {z | z ∈ wormVertices})
 (hv : toPlane v ∈ {z | z ∈ wormVertices})
 (hw : toPlane w ∈ {z | z ∈ wormVertices}) :
 toPlane x ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have a0 : (0:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have b0 : (0:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  have c0 : (0:ℝ) ≤ (c:ℝ) := by exact_mod_cast hc
  have eqs : (a:ℝ)+(b:ℝ)+(c:ℝ)=1 := by exact_mod_cast hs
  have eqx : (x.1:ℝ)=(a:ℝ)*(u.1:ℝ)+(b:ℝ)*(v.1:ℝ)+(c:ℝ)*(w.1:ℝ) := by exact_mod_cast hx
  have eqy : (x.2:ℝ)=(a:ℝ)*(u.2:ℝ)+(b:ℝ)*(v.2:ℝ)+(c:ℝ)*(w.2:ℝ) := by exact_mod_cast hy
  apply mem_convexHull_of_exists_fintype ![(a:ℝ),(b:ℝ),(c:ℝ)] ![toPlane u,toPlane v,toPlane w]
  · intro i; fin_cases i
    · exact a0
    · exact b0
    · exact c0
  · simpa [Fin.sum_univ_three,Matrix.cons_val_two] using eqs
  · intro i; fin_cases i
    · exact hu
    · exact hv
    · exact hw
  · simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,toPlane]
    · exact eqx.symm
    · exact eqy.symm
end FifthGridGeometry
