import MonotonePaths

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- One certificate row uses a directional pair of weakly ordered paths.
The endpoints may be any two vertices in the same containing convex set. -/
structure ChainRow (K : Set Plane) where
  direction : Plane
  direction_ne_zero : direction ≠ 0
  start : Plane
  finish : Plane
  lower : List Plane
  upper : List Plane
  lower_ordered : Ascending K direction start finish lower
  upper_ordered : Ascending K direction start finish upper

def ChainRow.signedArea {K : Set Plane} (r : ChainRow K) : ℝ :=
  (turnSum r.start r.lower - turnSum r.start r.upper) / 2

theorem ChainRow.le_volume {K : Set Plane} (quad : QuadAreaSound) (hK : Convex ℝ K) (r : ChainRow K) :
    ENNReal.ofReal r.signedArea ≤ volume K :=
  monotonePaths_le_volume r.direction_ne_zero quad hK r.lower_ordered r.upper_ordered

/-- Exact nonnegative weights can mix directions and anchor pairs in a strict lower bound. -/
theorem weightedChains_strict {ι : Type*} {K : Set Plane} (quad : QuadAreaSound) (hK : Convex ℝ K)
    (indices : Finset ι) (rows : ι → ChainRow K) (weight : ι → ℝ)
    (hw : ∀ i ∈ indices, 0 ≤ weight i) (hs : 0 < ∑ i ∈ indices, weight i)
    {target : ℝ} (ht : 0 ≤ target)
    (certificate : target * (∑ i ∈ indices, weight i) <
      ∑ i ∈ indices, weight i * (rows i).signedArea) :
    ENNReal.ofReal target < volume K :=
  ofReal_lt_of_weightedArea indices weight (fun i => (rows i).signedArea)
    ht hw hs (fun i _ => (rows i).le_volume quad hK) certificate

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.weightedChains_strict

