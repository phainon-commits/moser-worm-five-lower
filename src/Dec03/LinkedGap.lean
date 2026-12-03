import Dec03.VerifiedEndpoint
import CheckpointFinal329
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open MoserWorm
namespace FifthStrict.Endpoint

structure LinkedLocal (a : Snapshot) (ledger : Ledger) (x : Nat → ℝ) (excluded : Prop) : Prop where
  rows : ∀ k src, a.lookup k = some src →
    (inBox nativeReal x 0 src → excluded) ∨
    ∃ j dst, ledger j = some dst ∧ (inBox nativeReal x 0 src → inBox nativeReal x 0 dst)

theorem linked_transfer (a : Snapshot) (ledger : Ledger) (x : Nat → ℝ) (exc : Prop)
    (rule : LinkedLocal a ledger x exc) (h : a.has x) : exc ∨ member x ledger := by
  obtain ⟨k,src,found,inside⟩ := h
  rcases rule.rows k src found with bad | ⟨j,d,hit,kept⟩
  · exact .inl (bad inside)
  · exact .inr ⟨j,d,hit,kept inside⟩

structure LinkedStages (p : Placement) (w : ℂ ≃ᵢ ℂ) : Prop where
  depth3 : DepthEvidence (nativeCoord p) (U4 < normArea5 p w)
  hybrid : HybridEvidence (nativeCoord p) (U4 < normArea5 p w)
  native3 : IndexedEvidence native3Bank hybridView native3View (nativeCoord p) (U4 < normArea5 p w)
  fifth0 : IndexedEvidence fifth0Bank native3View fifth0View (nativeCoord p) (U4 < normArea5 p w)
  adaptiveFirst : IndexedEvidence firstAdaptiveBank fifth0View firstAdaptiveView (nativeCoord p) (U4 < normArea5 p w)
  adaptiveTail : IndexedEvidence tailAdaptiveBank firstAdaptiveView tailAdaptiveView (nativeCoord p) (U4 < normArea5 p w)
  mixed : LocalReduction tailAdaptiveView mixedView (nativeCoord p) (U4 < normArea5 p w)
  stationary : LinkedLocal mixedView linkedStationary (nativeCoord p) (U4 < normArea5 p w)
  lateProofs : StepSemantics (nativeCoord p) (U4 < normArea5 p w) archivedFiveAreaTimeline linkedStationary

theorem tail_from_linked (ev : ∀ p w, LinkedStages p w) : ExactCandidateToFrozenArea := by
  intro p w h small
  let point := nativeCoord p
  have no : ¬ U4 < normArea5 p w := not_lt_of_ge small
  let e := ev p w
  have z0 := (depth_transfer point _ e.depth3 h).resolve_left no
  have z1 := (hybrid_transfer point _ e.hybrid z0).resolve_left no
  have z2 := (indexed_transfer native3Bank hybridView native3View point _ e.native3 z1).resolve_left no
  have z3 := (indexed_transfer fifth0Bank native3View fifth0View point _ e.fifth0 z2).resolve_left no
  have z4 := (indexed_transfer firstAdaptiveBank fifth0View firstAdaptiveView point _ e.adaptiveFirst z3).resolve_left no
  have z5 := (indexed_transfer tailAdaptiveBank firstAdaptiveView tailAdaptiveView point _ e.adaptiveTail z4).resolve_left no
  have z6 := (local_transfer tailAdaptiveView mixedView point _ e.mixed z5).resolve_left no
  have z7 := (linked_transfer mixedView linkedStationary point _ e.stationary z6).resolve_left no
  exact linked_to_frozen point ((step_semantics_compose point _ archivedFiveAreaTimeline linkedStationary e.lateProofs z7).resolve_left no)

theorem linked_gap (high : ProjectionBands.RemainingHigh) (prior : Continuation.PriorEvidence)
    (ev : ∀ p w, LinkedStages p w) (localEvidence : Continuation.OpenLocal) :
    (1 / 10^48 : ℝ) < mu5 - mu4 := by
  apply positive_gap_from_area_certificate _ (Continuation.recover_local (Continuation.local_after_five_rows localEvidence))
  exact historical_area_from_first_and_tail ⟨ProjectionBands.recover_high high,prior.a,prior.b⟩ (tail_from_linked ev)

#print axioms linked_gap
end FifthStrict.Endpoint
