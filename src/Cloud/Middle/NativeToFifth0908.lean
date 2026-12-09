import Coverage.Historical.Snapshots.native3View
import Coverage.Historical.Snapshots.fifth0View
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifth0908
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((908,40,0,0),(908,40,0,0),[(0,9432317002704587),(367860363105478894,396157314113592655),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]),
((908,40,1,0),(908,40,1,0),[(0,9432317002704587),(367860363105478894,396157314113592655),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-17221764975064777,0)]),
((908,40,2,0),(908,40,2,0),[(0,9432317002704587),(367860363105478894,396157314113592655),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]),
((908,661,0,0),(908,661,0,0),[(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]),
((908,661,1,0),(908,661,1,0),[(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(-8610882487532389,0)])
]

private theorem landed_check : CloudMiddle.checkLandedPart native3View fifth0View 908 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    native3View.lookup landed[i].1 = some landed[i].2.2 ∧
    fifth0View.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart native3View fifth0View 908 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete : CloudMiddle.fastSourceComplete native3View 908 rejected landed = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 908)
    (fromSource : native3View.lookup id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  have found := source_mem fromSource
  rw [belong] at found
  rcases CloudMiddle.sourceComplete_of_fast source_complete found with cut | ⟨y, heq⟩
  · exact .inl (reject (id,b) cut p w hit)
  · have hb := congrArg Prod.snd heq
    exact area_or_land y p w (hb ▸ hit)
#print axioms coverage

end FifthStrict.CloudMiddle.NativeToFifth0908
