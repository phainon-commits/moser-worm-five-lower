import NormalizeFive
import CenterDisks
open MoserWorm Complex Set MeasureTheory
open scoped ENNReal
namespace FifthStrict

noncomputable def normHull5 (p : Placement) (w : ℂ ≃ᵢ ℂ) : Set ℂ :=
  convexHull ℝ (placedVertices p ∪ w '' {z | z ∈ wormVertices})
def InsideRootTranslations (p : Placement) : Prop :=
  ∀ i, |(p.translation i).re| < (603894/1000000 : ℝ) ∧
       |(p.translation i).im| < (478/1000 : ℝ)

theorem normalized_small_in_root (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (cheap : normArea5 p w ≤ U4) : InsideRootTranslations p := by
  let K := normHull5 p w
  have hc : Convex ℝ K := convex_convexHull ℝ _
  have h4 : placementHull p ⊆ K := convexHull_mono (Set.subset_union_left (t := w '' {z | z ∈ wormVertices}))
  have hfin : IsCompact K :=
    ((placedVertices_finite p).union ((List.finite_toSet wormVertices).image w)).isCompact_convexHull ℝ
  have hv : ENNReal.ofReal (normArea5 p w) = volume K :=
    ENNReal.ofReal_toReal hfin.measure_lt_top.ne
  have b : U4 ≤ (241/1000 : ℝ) := by norm_num [U4,U4Q]
  have hcap : volume K ≤ ENNReal.ofReal (241/1000 : ℝ) :=
    hv ▸ ENNReal.ofReal_le_ofReal (cheap.trans b)
  exact MoserWorm.GlobalStrict.Four.placement_domain_guard_unconditional hc p h4 hcap

#print axioms normalized_small_in_root
end FifthStrict

