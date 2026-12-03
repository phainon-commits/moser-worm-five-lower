import Cloud.Route.Crop.AppliedLinksPart0318Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0318Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((318,839,5,0),P318L839S5O0.box),((318,839,6,0),P318L839S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP318L839S5O0 : source (318,839,5,0) = some P318L839S5O0.box := by decide +kernel
theorem sourceP318L839S6O0 : source (318,839,6,0) = some P318L839S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (318,839,5,0) ∨ k = (318,839,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0318.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1
  · subst k
    have same : P318L839S5O0.box = b := Option.some.inj (sourceP318L839S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0001.rowP318L839S5O0 p w inside
  · subst k
    have same : P318L839S6O0.box = b := Option.some.inj (sourceP318L839S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0001.rowP318L839S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0318Block0001
