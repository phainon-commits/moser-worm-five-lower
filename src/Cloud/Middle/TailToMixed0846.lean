import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0846
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((846,88,0,0),(846,88,0,0),[(9432317002704587,18864634005409174),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,0),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,4305441243766194)]),
((846,88,1,0),(846,88,1,0),[(9432317002704587,18864634005409174),(360786125353450453,367860363105478894),(0,7074237752028440),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,0),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,4305441243766194)]),
((846,517,0,0),(846,517,0,0),[(14148475504056880,15327515129394953),(374934600857507334,382008838609535774),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),
((846,517,1,0),(846,517,1,0),[(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),
((846,517,2,0),(846,517,2,0),[(14148475504056880,18864634005409174),(374934600857507334,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]),
((846,517,3,0),(846,517,3,0),[(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]),
((846,517,4,0),(846,517,4,0),[(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]),
((846,561,0,0),(846,561,0,0),[(9432317002704587,10611356628042660),(389083076361564214,396157314113592655),(14148475504056880,15032755223060435),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 846 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 846 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart tailAdaptiveView 846).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 846)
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

end FifthStrict.CloudMiddle.TailToMixed0846
