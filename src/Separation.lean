import GlobalCertificate
import Coverage.Historical.UnifiedEntry
namespace FifthStrict

/-- The exact lower separation supplied by the two rational four-body bounds. -/
theorem separation_exact (first : WormCoverage.Historical.FirstAreaSemantics)
    (continuation : ExactCandidateToFrozenArea) (geometry : LocalAreaSemantics) :
    U4 - Tight.tight ≤ mu5 - mu4 := by
  have hist : HistoricalAreaReduction := historical_area_from_first_and_tail first continuation
  have h5 := le_mu5 U4 (fun p => (every_pose_above_of_certificate hist geometry p).le)
  have h4 := (mu4_le Upper.upperPose).trans Tight.actual_tight
  linarith

theorem refined_upper_strict : mu4 < U4 := by
  have h4 := (mu4_le Upper.upperPose).trans Tight.actual_tight
  have h : Tight.tight < U4 := by norm_num [Tight.tight,Tight.tightQ,U4,U4Q]
  exact h4.trans_lt h

theorem positive_gap_from_history (first : WormCoverage.Historical.FirstAreaSemantics)
    (continuation : ExactCandidateToFrozenArea) (geometry : LocalAreaSemantics) :
    (1/10^48 : ℝ) < mu5-mu4 := by
  apply lt_of_lt_of_le _ (separation_exact first continuation geometry)
  norm_num [Tight.tight,Tight.tightQ,U4,U4Q]
#print axioms separation_exact
#print axioms refined_upper_strict
#print axioms positive_gap_from_history
end FifthStrict
