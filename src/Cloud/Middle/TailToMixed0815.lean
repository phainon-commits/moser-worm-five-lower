import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0815
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((815,28,0,0),(815,28,0,0),[(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,2719696793371278),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),
((815,28,1,0),(815,28,1,0),[(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]),
((815,28,2,0),(815,28,2,0),[(0,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]),
((815,28,3,0),(815,28,3,0),[(0,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]),
((815,28,4,0),(815,28,4,0),[(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),
((815,28,5,0),(815,28,5,0),[(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]),
((815,28,6,0),(815,28,6,0),[(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),
((815,28,7,0),(815,28,7,0),[(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]),
((815,28,8,0),(815,28,8,0),[(0,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 815 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 815 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart tailAdaptiveView 815).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 815)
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

end FifthStrict.CloudMiddle.TailToMixed0815
