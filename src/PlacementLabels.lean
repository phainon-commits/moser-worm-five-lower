import MoserWorm.LowerBound.Placement
import WeightedArea

open Set

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- The certificate's zero-based labels are L's endpoints, then T, U, C. -/
def labeledVertices (p : Placement) : List Plane :=
  [(-(1 / 2) : Plane), (1 / 2 : Plane)] ++
    ([0,1,2] : List (Fin 3)).flatMap fun i => (vertices i).map (placeVertex p i)

theorem labeledVertices_length (p : Placement) : (labeledVertices p).length = 13 := rfl

theorem labeledVertices_mem_placedVertices {p : Placement} {q : Plane}
    (hq : q ∈ labeledVertices p) : q ∈ placedVertices p := by
  unfold labeledVertices at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · apply Or.inl
    simpa only [List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff,
      mem_singleton_iff] using hq
  · apply Or.inr
    rw [List.mem_flatMap] at hq
    obtain ⟨i,_,hi⟩ := hq
    rw [List.mem_map] at hi
    obtain ⟨z,hz,rfl⟩ := hi
    exact mem_iUnion.mpr ⟨i,z,hz,rfl⟩

/-- Realizes an integer certificate label in the actual four-worm placement. -/
def labeledVertex (p : Placement) (i : Fin 13) : Plane :=
  (labeledVertices p)[i.val]'(by rw [labeledVertices_length]; exact i.isLt)

theorem labeledVertex_mem_hull (p : Placement) (i : Fin 13) :
    labeledVertex p i ∈ placementHull p :=
  subset_convexHull ℝ _ (labeledVertices_mem_placedVertices (List.getElem_mem _))

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.labeledVertex_mem_hull

