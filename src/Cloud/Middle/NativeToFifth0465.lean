import Coverage.Historical.Snapshots.native3View
import Coverage.Historical.Snapshots.fifth0View
import Cloud.Middle.SnapshotCoverage
import Cloud.Middle.Native3Exception11
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifth0465
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((465,70,0,0),(465,70,0,0),[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(0,5439393586742556),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]),
((465,70,1,0),(465,70,1,0),[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]),
((465,70,2,0),(465,70,2,0),[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]),
((465,70,3,0),(465,70,3,0),[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]),
((465,70,5,0),(465,70,4,0),[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]),
((465,70,6,0),(465,70,5,0),[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)])
]

private theorem landed_check : CloudMiddle.checkLandedPart native3View fifth0View 465 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    native3View.lookup landed[i].1 = some landed[i].2.2 ∧
    fifth0View.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart native3View fifth0View 465 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := [((465,70,4,0),FifthStrict.CloudMiddle.Native3Exception11.boxWhole)]

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (List.forall_mem_cons.mpr ⟨FifthStrict.CloudMiddle.Native3Exception11.areaWhole,(by simp)⟩)

theorem source_complete :
    (decodedPart native3View 465).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 465)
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

end FifthStrict.CloudMiddle.NativeToFifth0465
