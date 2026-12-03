import Coverage.Historical.Pipeline
import Coverage.SegmentedData.FrozenReal

open MoserWorm WormCoverage

namespace FifthStrict

/-- Only historical exclusions valid on the ordinary five-area account
may justify this transport.  The premise is conditional on the same
normalized placement and the same independently placed fifth worm. -/
def ExactCandidateToFrozenArea : Prop :=
  ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ),
    Historical.HistoricalExactCandidate (nativeCoord p) →
    normArea5 p w ≤ U4 →
    WormCoverage.GlobalData.FrozenFiveAreaContains (nativeCoord p)

/-- Imports the checked first transition, allowing the unified entry
to use the historical hypothesis in two explicit pieces. -/
theorem historical_area_from_first_and_tail
    (first : Historical.FirstAreaSemantics) (tail : ExactCandidateToFrozenArea) :
    ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Partition.inPart (nativeCoord p) →
      normArea5 p w ≤ U4 → WormCoverage.GlobalData.FrozenFiveAreaContains (nativeCoord p) :=
  fun p w partition small => tail p w (Historical.candidate_of_small_pose first p w partition small) small

#print axioms historical_area_from_first_and_tail
end FifthStrict
