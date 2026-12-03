import TightUpper
import OriginalPartition
import Coverage.SegmentedData.FrozenReal

open Set MeasureTheory Complex MoserWorm
open WormCoverage WormCoverage.GlobalData
namespace FifthStrict

/-- Two explicit semantic obligations remain for a certificate proof of strictness.
The historical obligation supplies membership in the frozen area frontier for
a putative small placement. Local semantics apply to five-area rows only. -/
def HistoricalAreaReduction : Prop :=
  ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Partition.inPart (nativeCoord p) →
    normArea5 p w ≤ U4 → FrozenFiveAreaContains (nativeCoord p)

def LocalAreaSemantics : Prop :=
  ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ),
    (∀ r ∈ FrozenFiveAreaOrdinary, holdsSome nativeReal (nativeCoord p) r.cuts → U4 < normArea5 p w) ∧
    (∀ r ∈ FrozenFiveAreaExceptional, ∀ c ∈ r.tree.proofBoxes,
      inBox nativeReal (nativeCoord p) 0 c → U4 < normArea5 p w)

theorem every_pose_above_of_certificate (history : HistoricalAreaReduction)
    (localSem : LocalAreaSemantics) (g : FivePose) : U4 < area5 g := by
  by_contra! h
  obtain ⟨p,w,ang,eq⟩ := normalize_five g
  have inside := history p w (Partition.small_pose_in_part p w ang (eq.trans_le h)) (eq.trans_le h)
  have exc := frozenFiveAreaExclusion (nativeCoord p) (U4 < normArea5 p w)
    (localSem p w).1 (localSem p w).2 inside
  rw [eq] at exc
  exact (not_lt_of_ge h) exc

theorem strict_from_area_certificate (history : HistoricalAreaReduction)
    (localSem : LocalAreaSemantics) (attain : ∃ g, area5 g = mu5) :
    mu4 ≤ U4 ∧ U4 < mu5 :=
  strict_of_attained_budget ⟨Upper.upperPose, Upper.actual_upper_witness⟩
    (every_pose_above_of_certificate history localSem) attain

/-- The strict comparison needs no attained infimum: the same four-body pose
has a certified, strictly smaller rational exterior polygon. -/
theorem positive_gap_from_area_certificate (history : HistoricalAreaReduction)
    (localSem : LocalAreaSemantics) : (1 / 10^48 : ℝ) < mu5-mu4 :=
  Tight.separation_of_pointwise (fun g => (every_pose_above_of_certificate history localSem g).le)

#print axioms positive_gap_from_area_certificate
#print axioms normalized_transport
#print axioms strict_from_area_certificate
end FifthStrict
