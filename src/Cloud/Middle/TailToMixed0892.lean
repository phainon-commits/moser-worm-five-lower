import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Cloud.Middle.SnapshotCoverage
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixed0892
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def landed : Array (Later.SourceId × Later.SourceId × Box) := #[
((892,241,0,0),(892,241,0,0),[(0,1179039625338073),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(-1614540466412324,-1076360310941549)]),
((892,241,1,0),(892,241,1,0),[(0,4716158501352293),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,-1076360310941549)]),
((892,241,2,0),(892,241,2,0),[(0,4716158501352293),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]),
((892,298,0,0),(892,298,0,0),[(0,2358079250676146),(374934600857507334,382008838609535774),(3537118876014220,5305678314021330),(19037877553598947,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-1614540466412324,-1076360310941549)]),
((892,336,0,0),(892,336,0,0),[(0,1179039625338073),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-1614540466412324,-1076360310941549)]),
((892,336,1,0),(892,336,1,0),[(0,4716158501352293),(382008838609535774,389083076361564214),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)])
]

private theorem landed_check : CloudMiddle.checkLandedPart tailAdaptiveView mixedView 892 landed = true := by native_decide
theorem landed_exact : ∀ i : Fin landed.size,
    tailAdaptiveView.lookup landed[i].1 = some landed[i].2.2 ∧
    mixedView.lookup landed[i].2.1 = some landed[i].2.2 :=
  CloudMiddle.landed_of_checkPart tailAdaptiveView mixedView 892 landed landed_check

theorem area_or_land (i : Fin landed.size) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p landed[i].2.2) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) :=
  .inr ⟨landed[i].2.1,landed[i].2.2,(landed_exact i).2,hit⟩


def rejected : List (Later.SourceId × Box) := []

theorem reject : ∀ x ∈ rejected, ∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w := by
  unfold rejected
  exact (by simp)

theorem source_complete :
    (decodedPart tailAdaptiveView 892).all
      (fun x => decide (x ∈ rejected) || landed.any (fun y => decide (x = (y.1,y.2.2)))) = true := by native_decide

theorem coverage (id : Later.SourceId) (b : Box) (belong : id.1 = 892)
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

end FifthStrict.CloudMiddle.TailToMixed0892
