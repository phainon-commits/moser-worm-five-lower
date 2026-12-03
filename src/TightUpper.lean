import TightRectangle
import ActualUpper
open Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.Tight
open FifthStrict.Upper (coord lowTerm highTerm weights valAt fitPoint single_term upperPose
  upperPoint upperPose_vertices_subset explicit_enclosure)
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem box_arithmetic : ∀ i j,
    coord (lo i) j ≤ ∑ t, lowTerm (weights i j t) t ∧
    (∑ t, highTerm (weights i j t) t) ≤ coord (hi i) j := by decide +kernel

theorem coord_bounded (i j) : (coord (lo i) j : ℝ) ≤ valAt i j ∧
    valAt i j ≤ (coord (hi i) j : ℝ) := by
  obtain ⟨hl,hh⟩ := box_arithmetic i j
  have bl : (coord (lo i) j : ℝ) ≤ ∑ t, (lowTerm (weights i j t) t : ℝ) := by exact_mod_cast hl
  have bh : (∑ t, (highTerm (weights i j t) t : ℝ)) ≤ (coord (hi i) j : ℝ) := by exact_mod_cast hh
  exact ⟨bl.trans (Finset.sum_le_sum (fun t _ => (single_term _ t).1)),
    (Finset.sum_le_sum (fun t _ => (single_term _ t).2)).trans bh⟩

theorem fit_in_region (i) : fitPoint i ∈ region := by
  apply region_of_box i
  · exact (coord_bounded i 0).1
  · exact (coord_bounded i 0).2
  · exact (coord_bounded i 1).1
  · exact (coord_bounded i 1).2

theorem upperPose_area_le {K : Set ℂ} (hK : Convex ℝ K)
    (hpts : ∀ i, upperPoint i ∈ K) (hvol : volume K ≤ ENNReal.ofReal tight) :
    area4 upperPose ≤ tight := by
  have hsets : jointVertices upperPose ⊆ K :=
    upperPose_vertices_subset.trans (by rintro _ ⟨i,rfl⟩; exact hpts i)
  have hm : volume (body4 upperPose) ≤ volume K :=
    measure_mono (convexHull_min hsets hK)
  have hn : 0 ≤ tight := by norm_num [tight, tightQ]
  have htop : volume K ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal hn] at hr
  exact (ENNReal.toReal_mono htop hm).trans hr


theorem actual_tight : area4 upperPose ≤ tight :=
  upperPose_area_le region_convex (fun i => by rw [explicit_enclosure]; exact fit_in_region i) volume_region_le

theorem separation_of_pointwise (h : ∀ g, U4 ≤ area5 g) : (1 / 10^48 : ℝ) < mu5-mu4 := by
  have hs : (1 / 10^48 : ℚ) < U4Q-tightQ := by decide +kernel
  have hr : (1 / 10^48 : ℝ) < U4-tight := by
    norm_num [U4,U4Q,tight,tightQ]
  have h4 := (mu4_le upperPose).trans actual_tight
  have h5 := le_mu5 U4 h
  linarith

#print axioms actual_tight
#print axioms separation_of_pointwise
end FifthStrict.Tight
