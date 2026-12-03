import UpperPose
import UpperEnclosure

open Set MeasureTheory Complex MoserWorm
namespace FifthStrict.Upper
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem explicit_enclosure (i : Fin 13) : upperPoint i = fitPoint i := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [upperPoint, fitPoint, valAt, weights, vars, Fin.sum_univ_succ, upperAt,
      upperTransform_re, upperTransform_im, rotC, rotS, upperH, upperX, upperY,
      upperCos, upperSin, upperCosDouble, upperSinDouble, Matrix.cons_val_two] <;> ring

theorem actual_upper_witness : area4 upperPose ≤ U4 :=
  upperPose_area_le region_convex (fun i => by rw [explicit_enclosure]; exact fit_in_region i) volume_region_le

theorem four_minimum_upper : mu4 ≤ U4 := (mu4_le upperPose).trans actual_upper_witness

#print axioms explicit_enclosure
#print axioms actual_upper_witness
#print axioms four_minimum_upper
end FifthStrict.Upper
