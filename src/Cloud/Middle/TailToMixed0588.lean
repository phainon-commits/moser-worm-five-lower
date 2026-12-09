import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0588
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((588,74,0,0),(588,74,0,0),[(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,2719696793371278),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]),
((588,74,1,0),(588,74,1,0),[(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]),
((588,74,2,0),(588,74,2,0),[(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]),
((588,86,0,0),(588,86,0,0),[(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]),
((588,86,1,0),(588,86,1,0),[(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 588 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 588 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete : CloudMiddle.fastSourceComplete tailAdaptiveView 588 rejected landed = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 588)
    (fromSource : tailAdaptiveView.lookup id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  have found := source_mem fromSource
  rw [belong] at found
  rcases CloudMiddle.sourceComplete_of_fast source_complete found with cut | ⟨y, heq⟩
  · exact .inl (reject (id,b) cut p w hit)
  · have hb := congrArg Prod.snd heq
    exact area_or_land y p w (hb ▸ hit)
#print axioms coverage

end FifthStrict.CloudMiddle.TailToMixed0588
