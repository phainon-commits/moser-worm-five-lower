import Cloud.Route.Crop.AppliedLinksPart0815Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0815Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((815,28,8,0),P815L28S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP815L28S8O0 : source (815,28,8,0) = some P815L28S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (815,28,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0815.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  have h0 := source_cases k b found
  subst k
  have same : P815L28S8O0.box = b := Option.some.inj (sourceP815L28S8O0.symm.trans found)
  subst b
  exact AppliedLinksPart0815Block0000.rowP815L28S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0815Block0000
