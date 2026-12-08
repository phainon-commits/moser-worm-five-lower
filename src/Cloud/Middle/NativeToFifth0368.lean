import Coverage.Historical.Snapshots.native3View
import Coverage.Historical.Snapshots.fifth0View
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifth0368
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((368,330,0,0),(368,330,0,0),[(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]),
((368,330,1,0),(368,330,1,0),[(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]),
((368,330,2,0),(368,330,2,0),[(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]),
((368,517,0,0),(368,517,0,0),[(66026219018932111,70742377520284405),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(-4305441243766195,0)]),
((368,588,0,0),(368,588,0,0),[(66026219018932111,75458536021636699),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0)]),
((368,842,0,0),(368,842,0,0),[(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)])
]

private theorem landed_check : CloudMiddle.checkLandedPart native3View fifth0View 368 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    native3View.lookup landed[i].1 = some landed[i].2.2 ∧
    fifth0View.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart native3View fifth0View 368 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart native3View 368).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 368)
    (fromSource : native3View.lookup id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  have found := source_mem fromSource
  rw [belong] at found
  have ok := List.all_eq_true.mp source_complete (id,b) found
  rcases Bool.or_eq_true_iff.mp ok with cut | land
  · exact .inl (reject (id,b) (of_decide_eq_true cut) p w hit)
  · obtain ⟨y,hy,heq⟩ := Array.any_eq_true.mp land
    have hb := congrArg Prod.snd (of_decide_eq_true heq)
    exact area_or_land ⟨y,hy⟩ p w (hb ▸ hit)
#print axioms coverage

end FifthStrict.CloudMiddle.NativeToFifth0368
