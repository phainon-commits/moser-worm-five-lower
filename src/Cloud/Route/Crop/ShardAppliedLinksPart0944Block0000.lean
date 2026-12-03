import Cloud.Route.Crop.AppliedLinksPart0944Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0944Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((944,126,0,0),P944L126S0O0.box),((944,126,3,0),P944L126S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP944L126S0O0 : source (944,126,0,0) = some P944L126S0O0.box := by decide +kernel
theorem sourceP944L126S3O0 : source (944,126,3,0) = some P944L126S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (944,126,0,0) ∨ k = (944,126,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0944.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1
  · subst k
    have same : P944L126S0O0.box = b := Option.some.inj (sourceP944L126S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0944Block0000.rowP944L126S0O0 p w inside
  · subst k
    have same : P944L126S3O0.box = b := Option.some.inj (sourceP944L126S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0944Block0000.rowP944L126S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0944Block0000
