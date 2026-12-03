import GridPlaced
import CircleChart
import Mathlib.Tactic.Ring
namespace FifthGridSupport
open FifthGridMap FifthStrict.CircleChart
noncomputable def gridComplex (i : Nat) : ℂ :=
 let p := grid.getD i (0,0); ⟨(p.1:ℝ),(p.2:ℝ)⟩
noncomputable def chartComplex (h k i : Nat) : ℂ :=
 let p := coord h k i; ⟨(p.1:ℝ),(p.2:ℝ)⟩
theorem chart_eq (h : Fin 2) (k : Fin 4) (i : Fin 10) :
 chartComplex h k i = FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) (gridComplex i) := by
 fin_cases h <;> fin_cases k <;> fin_cases i <;>
 norm_num [chartComplex,gridComplex,coord,List.replicate,List.foldl,FifthGridMap.turn,grid,FifthStrict.CircleChart.turn,FifthStrict.CircleChart.flip,Complex.mul_re,Complex.mul_im,Complex.ext_iff]
theorem point_eq (i : Fin 10) : FifthGridPlaced.point i =
 FifthStrict.toPlane FifthGridWitness.center + gridComplex i / 10000000 := by
  fin_cases i <;> apply Complex.ext <;>
  norm_num [FifthGridPlaced.point,gridComplex,grid,FifthStrict.toPlane,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im]
theorem placed_point_chart (h : Fin 2) (k : Fin 4) (i : Fin 10) (t : ℝ) (b : ℂ) :
 unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) (FifthGridPlaced.point i)) + b =
 unitParam t * (chartComplex h k i / 10000000) +
 (unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) (FifthStrict.toPlane FifthGridWitness.center)) + b) := by
  rw [point_eq,chart_eq]
  fin_cases h <;> simp [FifthStrict.CircleChart.flip, map_add, map_div₀, map_ofNat] <;> ring
theorem raw_support_of_geometric (t nx ny px py den H bx byy : ℝ)
 (hd : 0 < den)
 (geom : den * (nx*((1-t^2)*px/(1+t^2)-2*t*py/(1+t^2)+bx) +
                 ny*(2*t*px/(1+t^2)+(1-t^2)*py/(1+t^2)+byy)) ≤ H) :
 den*((1-t^2)*(nx*px+ny*py)+2*t*(-nx*py+ny*px)+(1+t^2)*(nx*bx+ny*byy)) ≤ H*(1+t^2) := by
  have hp : 0 < 1+t^2 := by positivity
  have h := mul_le_mul_of_nonneg_right geom hp.le
  have hn : 1+t^2 ≠ 0 := ne_of_gt hp
  field_simp at h
  nlinarith
end FifthGridSupport







