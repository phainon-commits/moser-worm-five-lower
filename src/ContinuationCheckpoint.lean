import LastTerminalGlobal
import Simple270Strict
import VerticalBatch
import ProjectionBands
import Coverage.Historical.EndToEnd

open MoserWorm MoserWorm.GlobalStrict.Four MeasureTheory WormCoverage WormCoverage.GlobalData
namespace FifthStrict.Continuation

def ClosedHere (p : Placement) : Prop :=
  (∃ k, LastRect.InRaw (LastRect.sourceBoxes k) p) ∨
  LastRect.InRaw FifthSimple270.sourceBox p ∨
  (∃ i, VerticalBatch.InBox (VerticalBatch.boxes i) p) ∨
  (29/50 ≤ p.angle 2 ∧ p.angle 2 ≤ 64/25) ∨
  (234/1000 ≤ p.angle 0 ∧ p.angle 0 ≤ 813/1000)

theorem closed_above (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : ClosedHere p) :
    U4 < normArea5 p w := by
  rcases h with ⟨k,b⟩ | b | ⟨i,b⟩ | ⟨l,r⟩ | ⟨l,r⟩
  · exact lt_trans (by linarith [show (0:ℝ)<1/2^32 by positivity]) (LastCaps.all_terminals k p w b)
  · exact FifthSimple270.strict_five p w b
  · have hs : placementHull p ⊆ normHull5 p w := by rw [← hull_of_labels]; exact native4_subset5 p w
    have hv := (VerticalBatch.batch_strict i p b).trans_le (measure_mono hs)
    rw [← normArea_volume] at hv
    exact lt_of_not_ge (fun h' => (not_lt_of_ge (ENNReal.ofReal_le_ofReal h')) hv)
  · exact CrownBand.above_budget p w l r
  · exact lt_of_lt_of_le (by norm_num [U4,U4Q]) (TriangleBand.band_lower p w l r)

def LocalRemainder : Prop :=
  ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), ¬ ClosedHere p →
    (∀ r ∈ FrozenFiveAreaOrdinary, holdsSome nativeReal (nativeCoord p) r.cuts → U4 < normArea5 p w) ∧
    (∀ r ∈ FrozenFiveAreaExceptional, ∀ c ∈ r.tree.proofBoxes,
      inBox nativeReal (nativeCoord p) 0 c → U4 < normArea5 p w)

theorem recover_local (pending : LocalRemainder) : LocalAreaSemantics := by
  intro p w
  by_cases h : ClosedHere p
  · exact ⟨fun _ _ _ => closed_above p w h, fun _ _ _ _ _ => closed_above p w h⟩
  · exact pending p w h

structure PriorEvidence : Prop where
  a : ∀ p w part i b, Historical.OnArchive part → part.at i b .prior2483 →
    inBox nativeReal (nativeCoord p) 0 b → U4 < normArea5 p w
  b : ∀ p w part i b, Historical.OnArchive part → part.at i b .prior4052 →
    inBox nativeReal (nativeCoord p) 0 b → U4 < normArea5 p w

theorem gap_from_remaining (high : ProjectionBands.RemainingHigh) (old : PriorEvidence)
    (stages : ∀ p w, Historical.Upstream.EarlyAndLateEvidence p w) (localProof : LocalRemainder) :
    (1/10^48 : ℝ) < mu5 - mu4 := by
  apply positive_gap_from_area_certificate _ (recover_local localProof)
  exact Historical.Upstream.historical_area_reduction_from_partition
    ⟨ProjectionBands.recover_high high,old.a,old.b⟩ stages

#print axioms closed_above
#print axioms gap_from_remaining
end FifthStrict.Continuation

