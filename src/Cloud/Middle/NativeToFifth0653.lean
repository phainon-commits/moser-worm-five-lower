import Coverage.Historical.Snapshots.native3View
import Coverage.Historical.Snapshots.fifth0View
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifth0653
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((653,354,0,0),(653,354,0,0),[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),
((653,354,1,0),(653,354,1,0),[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]),
((653,381,0,0),(653,381,0,0),[(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]),
((653,381,1,0),(653,381,1,0),[(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]),
((653,381,2,0),(653,381,2,0),[(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]),
((653,382,0,0),(653,382,0,0),[(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)])
]

private theorem landed_check : CloudMiddle.checkLandedPart native3View fifth0View 653 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    native3View.lookup landed[i].1 = some landed[i].2.2 ∧
    fifth0View.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart native3View fifth0View 653 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart native3View 653).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 653)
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

end FifthStrict.CloudMiddle.NativeToFifth0653
