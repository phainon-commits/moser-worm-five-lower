import Coverage.Historical.Snapshots.native3View
import Coverage.Historical.Snapshots.fifth0View
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifth0151
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((151,36,0,0),(151,36,0,0),[(0,9432317002704587),(0,14148475504056880),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]),
((151,36,1,0),(151,36,1,0),[(0,9432317002704587),(0,14148475504056880),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]),
((151,36,2,0),(151,36,2,0),[(0,9432317002704587),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]),
((151,36,3,0),(151,36,3,0),[(0,9432317002704587),(0,14148475504056880),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]),
((151,36,4,0),(151,36,4,0),[(0,9432317002704587),(0,14148475504056880),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]),
((151,366,0,0),(151,366,0,0),[(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]),
((151,398,0,0),(151,398,0,0),[(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]),
((151,568,0,0),(151,568,0,0),[(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(212227132560853208,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388)])
]

private theorem landed_check : CloudMiddle.checkLandedPart native3View fifth0View 151 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    native3View.lookup landed[i].1 = some landed[i].2.2 ∧
    fifth0View.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart native3View fifth0View 151 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart native3View 151).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 151)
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

end FifthStrict.CloudMiddle.NativeToFifth0151
