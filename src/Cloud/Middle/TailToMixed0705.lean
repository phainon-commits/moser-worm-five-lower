import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0705
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((705,116,0,0),(705,116,0,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]),
((705,116,1,0),(705,116,1,0),[(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]),
((705,116,2,0),(705,116,2,0),[(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 705 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 705 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete : CloudMiddle.fastSourceComplete tailAdaptiveView 705 rejected landed = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 705)
    (fromSource : tailAdaptiveView.lookup id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  have found := source_mem fromSource
  rw [belong] at found
  rcases CloudMiddle.sourceComplete_of_fast source_complete found with cut | ⟨y, heq⟩
  · exact .inl (reject (id,b) cut p w hit)
  · have hb := congrArg Prod.snd heq
    exact area_or_land y p w (hb ▸ hit)
#print axioms coverage

end FifthStrict.CloudMiddle.TailToMixed0705
