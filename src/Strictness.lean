import WormData
import MoserWorm.LowerBound.Placement
import Mathlib.Data.Finset.Max

open Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict

abbrev FourPose := Fin 4 → (ℂ ≃ᵢ ℂ)
abbrev FivePose := FourPose × (ℂ ≃ᵢ ℂ)

noncomputable def body4 (g : FourPose) := convexHull ℝ (jointVertices g)
noncomputable def body5 (g : FivePose) :=
  convexHull ℝ (jointVertices g.1 ∪ g.2 '' {z | z ∈ wormVertices})
noncomputable def area4 (g : FourPose) := (volume (body4 g)).toReal
noncomputable def area5 (g : FivePose) := (volume (body5 g)).toReal
noncomputable def mu4 : ℝ := sInf (range area4)
noncomputable def mu5 : ℝ := sInf (range area5)
def U4Q : ℚ := 14964939352228430531691914633523518187018198613018091091953914935688515799479035281710730150589 /
  62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def U4 : ℝ := U4Q

theorem worm_trace_hull : convexHull ℝ (trace worm) = convexHull ℝ {z | z ∈ wormVertices} :=
  convexHull_trace_polyline _ (by decide)

theorem full_trace_hull (g : FivePose) :
    convexHull ℝ (jointVertices g.1 ∪ g.2 '' trace worm) = body5 g := by
  rw [← convexHull_convexHull_union_right, convexHull_image_isometry, worm_trace_hull,
    ← convexHull_image_isometry, convexHull_convexHull_union_right]
  rfl

theorem joint_finite (g : FourPose) : (jointVertices g).Finite := by
  apply Set.Finite.union (((finite_singleton _).insert _).image _)
  apply Set.finite_iUnion
  intro i
  exact (List.finite_toSet (vertices i)).image _

theorem body5_compact (g : FivePose) : IsCompact (body5 g) :=
  ((joint_finite g.1).union ((List.finite_toSet wormVertices).image g.2)).isCompact_convexHull ℝ

theorem area4_le_area5 (g : FivePose) : area4 g.1 ≤ area5 g := by
  apply ENNReal.toReal_mono (body5_compact g).measure_lt_top.ne
  exact measure_mono (convexHull_mono (Set.subset_union_left (t := g.2 '' {z | z ∈ wormVertices})))

theorem mu4_le (g : FourPose) : mu4 ≤ area4 g := by
  apply csInf_le _ (mem_range_self g)
  exact ⟨0, by rintro _ ⟨p, rfl⟩; exact ENNReal.toReal_nonneg⟩

theorem le_mu5 (b : ℝ) (h : ∀ g, b ≤ area5 g) : b ≤ mu5 := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨p, rfl⟩
  exact h p

theorem mu4_le_mu5 : mu4 ≤ mu5 :=
  le_mu5 _ (fun g => (mu4_le g.1).trans (area4_le_area5 g))

theorem strict_of_attained_budget (upper : ∃ g, area4 g ≤ U4)
    (all : ∀ g, U4 < area5 g) (attained : ∃ g, area5 g = mu5) :
    mu4 ≤ U4 ∧ U4 < mu5 := by
  obtain ⟨g, h⟩ := upper
  obtain ⟨p, hp⟩ := attained
  exact ⟨(mu4_le g).trans h, hp ▸ all p⟩

/-- Finite strict lower bounds can also give separation without a minimizer. -/
theorem strict_of_finite_budgets {ι : Type*} [Fintype ι] [Nonempty ι]
    (upper : ∃ g, area4 g ≤ U4) (b : ι → ℝ) (strict : ∀ i, U4 < b i)
    (covers : ∀ p, ∃ i, b i ≤ area5 p) : mu4 ≤ U4 ∧ U4 < mu5 := by
  classical
  obtain ⟨g, hg⟩ := upper
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  refine ⟨(mu4_le g).trans hg, (strict i).trans_le (le_mu5 _ ?_)⟩
  intro p
  obtain ⟨j, hj⟩ := covers p
  exact (hi j (Finset.mem_univ _)).trans hj

#print axioms full_trace_hull
#print axioms mu4_le_mu5
#print axioms strict_of_finite_budgets
end FifthStrict
