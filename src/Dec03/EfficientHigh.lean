import Dec03.CornerKernel
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate MoserWorm.LowerBound.Certificate.Chord WormCoverage
namespace FifthStrict.EfficientHigh

theorem weak_of_screen (q : IPoly Coordinate) (v : CornerProof.Vars)
    (h : Historical.screenCutoff ≤ CornerProof.lower q v) : Kernel.areaValid v q = true := by
  have budget : 239 * dfxOne ≤ 1000 * Historical.screenCutoff := by decide
  simp only [CornerProof.lower,le_max_iff] at h
  simp only [Kernel.areaValid,Kernel.bound_eq,Bool.or_eq_true,decide_eq_true_eq]
  rcases h with h|h
  · left; omega
  · right; omega

theorem literal_eq (b : PlacementBox) (f : AnnotatedLeaf) :
    OriginalAnnotated.accepts b f = CornerGeometric.accepts b f .done := by
  let q := CornerProof.polynomial b f
  let v := liftedBox b
  change ((CornerGeometric.shape b f && Kernel.areaValid v q) &&
      decide (Historical.screenCutoff ≤ CornerProof.lower q v)) =
    (CornerGeometric.shape b f && decide (Historical.screenCutoff ≤ CornerProof.lower q v))
  by_cases hc : Historical.screenCutoff ≤ CornerProof.lower q v
  · simp [hc,weak_of_screen q v hc]
  · simp [hc]

theorem direct_eq (f : AnnotatedLeaf) (b : Box) :
    OriginalAnnotated.rawCheck f b = CornerKernel.rawCheck f .done b := by
  rw [CornerKernel.raw_eq]
  unfold OriginalAnnotated.rawCheck CornerGeometric.rawCheck
  split <;> simp [literal_eq]

def check (r : FullHigh.Rule) (b : Box) : Bool :=
  match r with
  | .plain f => CornerKernel.rawCheck f .done b
  | .corner f t => CornerKernel.rawCheck f t b
  | .cheap => ProjectionBands.accepted b || Endpoint.extraAngles b || VerticalPairs.rawCheck b
  | .chord k => CrossPairs.rawCheck k b

theorem check_eq (r : FullHigh.Rule) (b : Box) : check r b = FullHigh.check r b := by
  cases r with
  | plain f => exact (direct_eq f b).symm
  | corner f t => exact CornerKernel.raw_eq _ _ _
  | cheap => rfl
  | chord k => rfl

#print axioms check_eq
end FifthStrict.EfficientHigh
