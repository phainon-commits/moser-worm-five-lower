import ContinuationCheckpoint
import Historical329Strict
import FrozenOrdinaryFirst
open MoserWorm MoserWorm.GlobalStrict.Four WormCoverage WormCoverage.GlobalData
namespace FifthStrict.Continuation

def OpenLocal : Prop :=
  ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), ¬ ClosedHere p →
    ¬ inBox nativeReal (nativeCoord p) 0 Historical329.raw →
    (∀ r ∈ FrozenFiveAreaOrdinary, r ∉ Ordinary.localRows →
      holdsSome nativeReal (nativeCoord p) r.cuts → U4 < normArea5 p w) ∧
    (∀ r ∈ FrozenFiveAreaExceptional, ∀ c ∈ r.tree.proofBoxes,
      inBox nativeReal (nativeCoord p) 0 c → U4 < normArea5 p w)

theorem local_after_five_rows (remn : OpenLocal) : LocalRemainder := by
  intro p w h
  by_cases raw : inBox nativeReal (nativeCoord p) 0 Historical329.raw
  · have h' := Historical329.entire p w raw
    exact ⟨fun _ _ _ => h',fun _ _ _ _ _ => h'⟩
  obtain ⟨first,second⟩ := remn p w h raw
  refine ⟨?_,second⟩
  intro r member placed
  by_cases doneRow : r ∈ Ordinary.localRows
  · exact Ordinary.local_semantics p w r doneRow placed
  · exact first r member doneRow placed

theorem gap_if_remaining (high : ProjectionBands.RemainingHigh) (old : PriorEvidence)
    (stages : ∀ p w, Historical.Upstream.EarlyAndLateEvidence p w) (pending : OpenLocal) :
    (1/10^48 : ℝ) < mu5-mu4 :=
  gap_from_remaining high old stages (local_after_five_rows pending)
#print axioms gap_if_remaining
end FifthStrict.Continuation

