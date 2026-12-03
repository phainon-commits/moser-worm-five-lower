import Cloud.Route.Crop.AppliedLinksPart0016Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0016Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((16,1113,4,0),P16L1113S4O0.box),((16,1113,6,0),P16L1113S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP16L1113S4O0 : source (16,1113,4,0) = some P16L1113S4O0.box := by decide +kernel
theorem sourceP16L1113S6O0 : source (16,1113,6,0) = some P16L1113S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (16,1113,4,0) ∨ k = (16,1113,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0016.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1
  · subst k
    have same : P16L1113S4O0.box = b := Option.some.inj (sourceP16L1113S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0001.rowP16L1113S4O0 p w inside
  · subst k
    have same : P16L1113S6O0.box = b := Option.some.inj (sourceP16L1113S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0001.rowP16L1113S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0016Block0001
