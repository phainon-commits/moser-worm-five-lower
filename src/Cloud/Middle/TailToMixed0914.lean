import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0914
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((914,459,0,0),(914,459,0,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(225491328345906533,226375608064910089),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(0,2152720621883097)]),
((914,459,1,0),(914,459,1,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(225491328345906533,226375608064910089),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(0,2152720621883097)]),
((914,459,2,0),(914,459,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(0,2152720621883097)]),
((914,459,3,0),(914,459,3,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(0,2152720621883097)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 914 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 914 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart tailAdaptiveView 914).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 914)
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

end FifthStrict.CloudMiddle.TailToMixed0914
