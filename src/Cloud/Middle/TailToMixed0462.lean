import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0462
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((462,53,0,0),(462,53,0,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),
((462,53,1,0),(462,53,1,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),
((462,53,2,0),(462,53,2,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),
((462,53,3,0),(462,53,3,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),
((462,53,4,0),(462,53,4,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),
((462,53,5,0),(462,53,5,0),[(0,9432317002704587),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),
((462,53,6,0),(462,53,6,0),[(0,9432317002704587),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 462 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 462 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart tailAdaptiveView 462).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 462)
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

end FifthStrict.CloudMiddle.TailToMixed0462
