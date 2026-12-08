import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0611
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((611,194,0,0),(611,194,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(0,4305441243766194)]),
((611,246,0,0),(611,246,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]),
((611,246,1,0),(611,246,1,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(0,5439393586742556),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]),
((611,318,0,0),(611,318,0,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,538180155470774)]),
((611,318,1,0),(611,318,1,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 611 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 611 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart tailAdaptiveView 611).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 611)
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

end FifthStrict.CloudMiddle.TailToMixed0611
