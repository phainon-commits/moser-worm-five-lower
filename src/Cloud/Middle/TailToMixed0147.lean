import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0147
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((147,265,0,0),(147,265,0,0),[(68384298269608258,70742377520284405),(22991272694092430,24759832132099540),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,0),(-22437498545313047,-21757574346970227),(-4843621399236970,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]),
((147,415,0,0),(147,415,0,0),[(68384298269608258,70742377520284405),(22991272694092430,24759832132099540),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-22437498545313047,-21757574346970227),(-4843621399236970,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]),
((147,415,1,0),(147,415,1,0),[(66026219018932111,70742377520284405),(21222713256085320,24759832132099540),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-22437498545313047,-21757574346970227),(-5381801554707744,-4305441243766195),(0,10878787173485113),(0,8610882487532388)]),
((147,508,0,0),(147,508,0,0),[(70742377520284405,73100456770960552),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(0,2719696793371278),(0,8610882487532388)]),
((147,508,1,0),(147,508,1,0),[(70742377520284405,73100456770960552),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,8610882487532388)]),
((147,508,2,0),(147,508,2,0),[(70742377520284405,75458536021636699),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(0,8610882487532388)]),
((147,508,3,0),(147,508,3,0),[(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(0,8610882487532388)]),
((147,508,4,0),(147,508,4,0),[(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(0,8610882487532388)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 147 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 147 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart tailAdaptiveView 147).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 147)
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

end FifthStrict.CloudMiddle.TailToMixed0147
