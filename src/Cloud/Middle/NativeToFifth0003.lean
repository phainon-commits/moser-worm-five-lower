import Coverage.Historical.Snapshots.native3View
import Coverage.Historical.Snapshots.fifth0View
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifth0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((3,140,0,0),(3,140,0,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]),
((3,140,1,0),(3,140,1,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]),
((3,140,2,0),(3,140,2,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),
((3,140,3,0),(3,140,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]),
((3,172,0,0),(3,172,0,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]),
((3,202,0,0),(3,202,0,0),[(56593902016227524,66026219018932111),(81353734148327062,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),
((3,202,1,0),(3,202,1,0),[(56593902016227524,66026219018932111),(81353734148327062,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-2719696793371279,0),(0,4305441243766194)])
]

private theorem landed_check : CloudMiddle.checkLandedPart native3View fifth0View 3 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    native3View.lookup landed[i].1 = some landed[i].2.2 ∧
    fifth0View.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart native3View fifth0View 3 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart native3View 3).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 3)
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

end FifthStrict.CloudMiddle.NativeToFifth0003
