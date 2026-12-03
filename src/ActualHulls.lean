import ActualDomain
import CircleChart
import LastRectBinding
open MoserWorm MoserWorm.GlobalStrict.Four Set Complex MeasureTheory
open scoped ENNReal
namespace FifthStrict

theorem labeled_range (p : Placement) : range (labeledVertex p) = placedVertices p := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact labeledVertices_mem_placedVertices (List.getElem_mem _)
  · intro vz
    have member : z ∈ labeledVertices p := by
      unfold placedVertices at vz
      unfold labeledVertices
      rw [List.mem_append]
      rcases vz with seg | shapes
      · left
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,List.mem_cons,List.not_mem_nil,or_false] using seg
      · right
        obtain ⟨i,v,vv,rfl⟩ := Set.mem_iUnion.mp shapes
        apply List.mem_flatMap.mpr
        refine ⟨i,?_,List.mem_map.mpr ⟨v,vv,rfl⟩⟩
        fin_cases i <;> simp
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem member
    exact ⟨⟨i,by simpa [labeledVertices_length] using hi⟩,he⟩

theorem hull_of_labels (p : Placement) : convexHull ℝ (range (labeledVertex p)) = placementHull p :=
  congrArg (convexHull ℝ) (labeled_range p)

theorem normHull5_convex (p : Placement) (w : ℂ ≃ᵢ ℂ) : Convex ℝ (normHull5 p w) := convex_convexHull ℝ _

theorem native4_subset5 (p : Placement) (w : ℂ ≃ᵢ ℂ) : convexHull ℝ (range (labeledVertex p)) ⊆ normHull5 p w := by
  rw [labeled_range]
  exact convexHull_mono (Set.subset_union_left (t := w '' {z | z ∈ wormVertices}))

theorem worm_subset5 (p : Placement) (w : ℂ ≃ᵢ ℂ) : w '' {z | z ∈ wormVertices} ⊆ normHull5 p w :=
  (Set.subset_union_right (s := placedVertices p)).trans (subset_convexHull ℝ _)

theorem normArea_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) :
    ENNReal.ofReal (normArea5 p w) = volume (normHull5 p w) := by
  have hc : IsCompact (normHull5 p w) :=
    ((placedVertices_finite p).union ((List.finite_toSet wormVertices).image w)).isCompact_convexHull ℝ
  exact ENNReal.ofReal_toReal hc.measure_lt_top.ne

#print axioms labeled_range
end FifthStrict
