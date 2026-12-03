import PlacementRows
import DomainArea
import MoserWorm.LowerBound.Fan

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- Keller's already formalized quadrilateral lemma supplies the strip argument's geometry. -/
theorem kellerQuadSound : QuadAreaSound := by
  intro p q u v
  apply DomainArea.quadrilateral_shoelace_le_volume (convex_convexHull ℝ _)
  all_goals exact subset_convexHull ℝ _ (by simp)

/-- In a native fan mixture, the same strict aggregation permits unnormalized integer weights. -/
theorem nativeWeightedFans_lt_placementVolume {ι : Type*}
    (p : Placement) (indices : Finset ι) (fans : ι → List (Fin 13)) (weight : ι → ℝ)
    (hw : ∀ i ∈ indices, 0 ≤ weight i) (hs : 0 < ∑ i ∈ indices, weight i)
    (hfan : ∀ i ∈ indices, FanConditions ((fans i).map (labeledVertex p)))
    {target : ℝ} (ht : 0 ≤ target)
    (certificate : target * (∑ i ∈ indices, weight i) <
      ∑ i ∈ indices, weight i * shoelace ((fans i).map (labeledVertex p))) :
    ENNReal.ofReal target < placementVolume p := by
  apply ofReal_lt_of_weightedArea indices weight
    (fun i => shoelace ((fans i).map (labeledVertex p))) ht hw hs _ certificate
  intro i hi
  apply (fan_shoelace_pos_le_volume _ (hfan i hi) (convex_convexHull ℝ _) _).2
  intro q hq
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  exact labeledVertex_mem_hull p j

/-- Signed, tilted chains with arbitrary anchors give a strict lower bound in the real placement. -/
theorem tiltedWeightedRows_lt_placementVolume {ι : Type*}
    (p : Placement) (indices : Finset ι) (rows : ι → LabelRow) (weight : ι → ℝ)
    (hw : ∀ i ∈ indices, 0 ≤ weight i) (hs : 0 < ∑ i ∈ indices, weight i)
    (hord : ∀ i ∈ indices, (rows i).Ordered p) {target : ℝ} (ht : 0 ≤ target)
    (certificate : target * (∑ i ∈ indices, weight i) <
      ∑ i ∈ indices, weight i * (rows i).area p) :
    ENNReal.ofReal target < placementVolume p :=
  weightedLabelRows_lt_placementVolume kellerQuadSound p indices rows weight hw hs
    hord ht certificate

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.kellerQuadSound
#print axioms MoserWorm.GlobalStrict.Four.nativeWeightedFans_lt_placementVolume
#print axioms MoserWorm.GlobalStrict.Four.tiltedWeightedRows_lt_placementVolume

