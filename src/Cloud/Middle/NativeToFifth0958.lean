import Coverage.Historical.Snapshots.native3View
import Coverage.Historical.Snapshots.fifth0View
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifth0958
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((958,24,0,0),(958,24,0,0),[(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]),
((958,24,1,0),(958,24,1,0),[(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]),
((958,24,2,0),(958,24,2,0),[(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]),
((958,24,3,0),(958,24,3,0),[(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]),
((958,24,4,0),(958,24,4,0),[(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]),
((958,24,5,0),(958,24,5,0),[(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)])
]

private theorem landed_check : CloudMiddle.checkLandedPart native3View fifth0View 958 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    native3View.lookup landed[i].1 = some landed[i].2.2 ∧
    fifth0View.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart native3View fifth0View 958 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete : CloudMiddle.fastSourceComplete native3View 958 rejected landed = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 958)
    (fromSource : native3View.lookup id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  have found := source_mem fromSource
  rw [belong] at found
  rcases CloudMiddle.sourceComplete_of_fast source_complete found with cut | ⟨y, heq⟩
  · exact .inl (reject (id,b) cut p w hit)
  · have hb := congrArg Prod.snd heq
    exact area_or_land y p w (hb ▸ hit)
#print axioms coverage

end FifthStrict.CloudMiddle.NativeToFifth0958
