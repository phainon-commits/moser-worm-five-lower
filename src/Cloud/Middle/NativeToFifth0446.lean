import Coverage.Historical.Snapshots.native3View
import Coverage.Historical.Snapshots.fifth0View
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifth0446
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((446,100,0,0),(446,100,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]),
((446,114,0,0),(446,114,0,0),[(0,2358079250676146),(120262041784483484,123799160660497704),(224607048626902978,226375608064910089),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]),
((446,147,0,0),(446,147,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)])
]

private theorem landed_check : CloudMiddle.checkLandedPart native3View fifth0View 446 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    native3View.lookup landed[i].1 = some landed[i].2.2 ∧
    fifth0View.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart native3View fifth0View 446 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart native3View 446).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 446)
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

end FifthStrict.CloudMiddle.NativeToFifth0446
