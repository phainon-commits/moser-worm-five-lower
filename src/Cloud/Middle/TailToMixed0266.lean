import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0266
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((266,683,0,0),(266,683,0,0),[(66026219018932111,75458536021636699),(141484755040568805,142369034759572360),(0,7074237752028440),(-22437498545313047,-21757574346970227),(0,1076360310941548),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),
((266,683,1,0),(266,683,1,0),[(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),
((266,683,2,0),(266,683,2,0),[(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),
((266,683,3,0),(266,683,3,0),[(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),
((266,683,4,0),(266,683,4,0),[(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),
((266,683,5,0),(266,683,5,0),[(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),
((266,683,6,0),(266,683,6,0),[(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 266 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 266 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart tailAdaptiveView 266).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 266)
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

end FifthStrict.CloudMiddle.TailToMixed0266
