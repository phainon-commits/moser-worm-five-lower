import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0067
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((67,93,0,0),(67,93,0,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-2690900777353873,-2152720621883098),(-5439393586742557,0),(0,4305441243766194)]),
((67,93,1,0),(67,93,1,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(0,4305441243766194)]),
((67,93,2,0),(67,93,2,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(0,4305441243766194)]),
((67,93,3,0),(67,93,3,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(0,4305441243766194)]),
((67,93,4,0),(67,93,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,4305441243766194)]),
((67,93,5,0),(67,93,5,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,4305441243766194)]),
((67,93,6,0),(67,93,6,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,4305441243766194)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 67 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 67 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete : CloudMiddle.fastSourceComplete tailAdaptiveView 67 rejected landed = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 67)
    (fromSource : tailAdaptiveView.lookup id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  have found := source_mem fromSource
  rw [belong] at found
  rcases CloudMiddle.sourceComplete_of_fast source_complete found with cut | ⟨y, heq⟩
  · exact .inl (reject (id,b) cut p w hit)
  · have hb := congrArg Prod.snd heq
    exact area_or_land y p w (hb ▸ hit)
#print axioms coverage

end FifthStrict.CloudMiddle.TailToMixed0067
