import MoserWorm.LowerBound.Certificate.LeafSound
import ActualHulls
import Coverage.Historical.Pipeline

open MoserWorm MoserWorm.LowerBound MeasureTheory
open MoserWorm.LowerBound.Certificate
namespace FifthStrict.HistoricalFan

/-- Dyadic lower endpoint of the stronger of two recorded interval extensions. -/
def bound (box : PlacementBox) (leaf : Leaf) : Int :=
  let vars := liftedBox box
  let poly := IPoly.sum (leaf.map fun f =>
    (shoelacePolynomial (selectedPoints (rotatedVertices box) f.labels)).scale (DIval.pt f.weight))
  max (centeredBound (collect (sortSupports (fun i j => coordinateCode i ≤ coordinateCode j) poly)) vars).lo
      (centeredBound poly vars).lo

def admissible (box : PlacementBox) (leaf : Leaf) : Bool :=
  anglesValid box && decide ((leaf.map WeightedFan.weight).sum ≤ dfxOne) &&
    leaf.all (fun f => decide (0 ≤ f.weight) &&
      polygonValid (liftedBox box) (selectedPoints (rotatedVertices box) f.labels))

private theorem weights_sum (box : PlacementBox) (leaf : Leaf) :
    ((realLeaf box leaf).map Prod.fst).sum = DIval.val ((leaf.map WeightedFan.weight).sum) := by
  induction leaf with
  | nil => simp [realLeaf, DIval.val]
  | cons f leaf ih =>
    change DIval.val f.weight + ((realLeaf box leaf).map Prod.fst).sum =
      DIval.val (f.weight + (leaf.map WeightedFan.weight).sum)
    rw [ih]
    simp only [DIval.val, Int.cast_add, add_div]

theorem valid_bound (box : PlacementBox) (leaf : Leaf) (ok : admissible box leaf)
    (p : Placement) (hb : box.Mem (placementCoordinates p)) :
    ENNReal.ofReal (DIval.val (bound box leaf)) ≤ placementVolume p := by
  simp only [admissible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨ang, weights⟩, fans⟩ := ok
  have vars := liftedBox_mem ang hb
  have unit := liftedParameters_unit box p
  have coeff := realLeaf_encloses ang leaf
  have a := (DIval.mem_iff_val.mp (centeredBound_precollect_mem coeff
    (fun i j => coordinateCode i ≤ coordinateCode j) vars)).1
  have b := centeredBound_lower coeff vars
  apply (ENNReal.ofReal_le_ofReal (q := (Corner.weightedShoelacePoly (realLeaf box leaf)).eval (liftedParameters box p)) ?_).trans
  · apply weightedShoelacePoly_le_volume_of_bounds unit (realLeaf box leaf)
    · intro t ht
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
      exact div_nonneg (by exact_mod_cast (fans f hf).1) (by positivity)
    · rw [weights_sum]
      unfold DIval.val
      exact (div_le_div_of_nonneg_right (Int.cast_le.mpr weights : (((leaf.map WeightedFan.weight).sum : Int) : ℝ) ≤ (dfxOne:ℝ)) (by positivity : (0:ℝ) ≤ 2^dfxS)).trans_eq (by norm_num [dfxOne,dfxS])
    · intro t ht
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
      exact polygonValid_le_volume (selectedPoints_encloses ang f.labels) unit vars
        (fans f hf).2 (placementHull_convex p) (selectedRealPoints_mem box p f.labels)
  · unfold bound
    rw [max_def]
    split <;> first | exact a | exact b

theorem high_five (box : PlacementBox) (leaf : Leaf) (ok : admissible box leaf)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (hb : box.Mem (placementCoordinates p)) :
    WormCoverage.nativeReal (bound box leaf) ≤ normArea5 p w := by
  have hs : placementHull p ⊆ normHull5 p w := by rw [← hull_of_labels]; exact native4_subset5 p w
  have hn := (valid_bound box leaf ok p hb).trans (measure_mono hs)
  rw [← normArea_volume] at hn
  have scale (m : Int) : WormCoverage.nativeReal m = DIval.val m := by
    norm_num [WormCoverage.nativeReal,WormCoverage.nativeScale,DIval.val,dfxS]
  rw [scale]
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hn

#print axioms valid_bound
#print axioms high_five
end FifthStrict.HistoricalFan

