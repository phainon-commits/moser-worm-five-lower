import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0526
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((526,35,0,0),(526,35,0,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(0,14148475504056880),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]),
((526,35,1,0),(526,35,1,0),[(0,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]),
((526,35,2,0),(526,35,2,0),[(0,18864634005409174),(254672559073023850,268821034577080730),(28296951008113761,42445426512170641),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]),
((526,43,0,0),(526,43,0,0),[(14148475504056880,16506554754733027),(254672559073023850,268821034577080730),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,8610882487532388)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 526 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 526 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart tailAdaptiveView 526).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 526)
    (fromSource : tailAdaptiveView.lookup id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  have found := source_mem fromSource
  rw [belong] at found
  have ok := List.all_eq_true.mp source_complete (id,b) found
  rcases Bool.or_eq_true_iff.mp ok with cut | land
  · exact .inl (reject (id,b) (of_decide_eq_true cut) p w hit)
  · obtain ⟨y,hy,heq⟩ := Array.any_eq_true.mp land
    have hb := congrArg Prod.snd (of_decide_eq_true heq)
    exact area_or_land ⟨y,hy⟩ p w (hb ▸ hit)
#print axioms coverage

end FifthStrict.CloudMiddle.TailToMixed0526
