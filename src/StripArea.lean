import Slab
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set Function
open scoped ENNReal BigOperators

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- The convex hull of one common strip's four boundary points. -/
def stripHull (p q u v : Plane) : Set Plane := convexHull ℝ ({p,q,v,u} : Set Plane)

theorem measurableSet_stripHull (p q u v : Plane) : MeasurableSet (stripHull p q u v) := by
  apply IsCompact.measurableSet
  apply Set.Finite.isCompact_convexHull
  simp

theorem stripHull_subset {K : Set Plane} (hK : Convex ℝ K) {p q u v : Plane}
    (hp : p ∈ K) (hq : q ∈ K) (hu : u ∈ K) (hv : v ∈ K) :
    stripHull p q u v ⊆ K := by
  apply convexHull_min _ hK
  rintro z (rfl | rfl | rfl | rfl)
  exacts [hp, hq, hv, hu]

/-- The four-vertex area interface supplied by Keller's chord bound. -/
def QuadAreaSound : Prop :=
  ∀ (p q u v : Plane), ENNReal.ofReal (shoelace [p,q,v,u]) ≤ volume (stripHull p q u v)

/-- Signed areas of finitely many ordered strips can be added within the same convex cover. -/
theorem strips_le_volume {ι : Type*} (quad : QuadAreaSound) (indices : Finset ι)
    {d : Plane} (hd : d ≠ 0) {K : Set Plane} (hK : Convex ℝ K)
    (lo hi : ι → ℝ) (p q u v : ι → Plane)
    (hord : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (hp : ∀ i ∈ indices, p i ∈ K ∩ slab d (lo i) (hi i))
    (hq : ∀ i ∈ indices, q i ∈ K ∩ slab d (lo i) (hi i))
    (hu : ∀ i ∈ indices, u i ∈ K ∩ slab d (lo i) (hi i))
    (hv : ∀ i ∈ indices, v i ∈ K ∩ slab d (lo i) (hi i)) :
    ENNReal.ofReal (∑ i ∈ indices, shoelace [p i,q i,v i,u i]) ≤ volume K := by
  let f := fun i => stripHull (p i) (q i) (u i) (v i)
  have hs (i) (hi' : i ∈ indices) : f i ⊆ K ∩ slab d (lo i) (hi i) :=
    stripHull_subset (hK.inter (convex_slab d _ _)) (hp i hi') (hq i hi') (hu i hi') (hv i hi')
  have hdis : Set.Pairwise (↑indices) (AEDisjoint (volume : Measure Plane) on f) := by
    intro i hi' j hj' hij
    have hsi : f i ⊆ slab d (lo i) (hi i) := (hs i hi').trans inter_subset_right
    have hsj : f j ⊆ slab d (lo j) (hi j) := (hs j hj').trans inter_subset_right
    rcases hord i hi' j hj' hij with h | h
    · exact (slab_aedisjoint d hd h).mono hsi hsj
    · exact (slab_aedisjoint d hd h).symm.mono hsi hsj
  have he : volume (⋃ i ∈ indices, f i) = ∑ i ∈ indices, volume (f i) :=
    measure_biUnion_finset₀ hdis (fun i _ => (measurableSet_stripHull _ _ _ _).nullMeasurableSet)
  let a := fun i => shoelace [p i,q i,v i,u i]
  have hn (i) (_ : i ∈ indices) : 0 ≤ max (a i) 0 := le_max_right _ _
  calc ENNReal.ofReal (∑ i ∈ indices, a i)
    _ ≤ ENNReal.ofReal (∑ i ∈ indices, max (a i) 0) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum (fun i _ => le_max_left _ _))
    _ = ∑ i ∈ indices, ENNReal.ofReal (a i) := by
        rw [ENNReal.ofReal_sum_of_nonneg hn]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : 0 ≤ a i
        · rw [max_eq_left h]
        · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_zero,
            ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]
    _ ≤ ∑ i ∈ indices, volume (f i) :=
        Finset.sum_le_sum (fun i _ => quad _ _ _ _)
    _ = volume (⋃ i ∈ indices, f i) := he.symm
    _ ≤ volume K := measure_mono (by
        intro x hx
        simp only [mem_iUnion] at hx
        obtain ⟨i,hi',hx⟩ := hx
        exact (hs i hi' hx).1)

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.strips_le_volume

