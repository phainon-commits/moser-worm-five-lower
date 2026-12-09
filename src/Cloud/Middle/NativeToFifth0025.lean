import Coverage.Historical.Snapshots.native3View
import Coverage.Historical.Snapshots.fifth0View
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifth0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((25,93,0,0),(25,93,0,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(0,5439393586742556),(-4305441243766195,0)]),
((25,93,1,0),(25,93,1,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(5439393586742556,10878787173485113),(-4305441243766195,0)]),
((25,93,2,0),(25,93,2,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(0,5439393586742556),(-4305441243766195,0)]),
((25,93,3,0),(25,93,3,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(0,5439393586742556),(-4305441243766195,0)]),
((25,93,4,0),(25,93,4,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(5439393586742556,10878787173485113),(-4305441243766195,0)]),
((25,93,5,0),(25,93,5,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(0,5439393586742556),(-4305441243766195,0)]),
((25,93,6,0),(25,93,6,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(5439393586742556,10878787173485113),(-4305441243766195,0)])
]

private theorem landed_check : CloudMiddle.checkLandedPart native3View fifth0View 25 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    native3View.lookup landed[i].1 = some landed[i].2.2 ∧
    fifth0View.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart native3View fifth0View 25 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete : CloudMiddle.fastSourceComplete native3View 25 rejected landed = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 25)
    (fromSource : native3View.lookup id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  have found := source_mem fromSource
  rw [belong] at found
  rcases CloudMiddle.sourceComplete_of_fast source_complete found with cut | ⟨y, heq⟩
  · exact .inl (reject (id,b) cut p w hit)
  · have hb := congrArg Prod.snd heq
    exact area_or_land y p w (hb ▸ hit)
#print axioms coverage

end FifthStrict.CloudMiddle.NativeToFifth0025
