import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0127
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((127,359,0,0),(127,359,0,0),[(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,13454503886769356),(0,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,4305441243766194)]),
((127,359,1,0),(127,359,1,0),[(9432317002704587,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,15069044353181679),(0,5439393586742556),(17221764975064777,25832647462597165),(0,2719696793371278),(0,4305441243766194)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 127 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 127 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete : CloudMiddle.fastSourceComplete tailAdaptiveView 127 rejected landed = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 127)
    (fromSource : tailAdaptiveView.lookup id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  have found := source_mem fromSource
  rw [belong] at found
  rcases CloudMiddle.sourceComplete_of_fast source_complete found with cut | ⟨y, heq⟩
  · exact .inl (reject (id,b) cut p w hit)
  · have hb := congrArg Prod.snd heq
    exact area_or_land y p w (hb ▸ hit)
#print axioms coverage

end FifthStrict.CloudMiddle.TailToMixed0127
