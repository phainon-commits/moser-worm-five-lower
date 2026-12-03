import Cloud.Route.Crop.AppliedLinksPart0336Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0336Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((336,247,0,0),P336L247S0O0.box),((336,247,1,0),P336L247S1O0.box),((336,247,2,0),P336L247S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP336L247S0O0 : source (336,247,0,0) = some P336L247S0O0.box := by decide +kernel
theorem sourceP336L247S1O0 : source (336,247,1,0) = some P336L247S1O0.box := by decide +kernel
theorem sourceP336L247S2O0 : source (336,247,2,0) = some P336L247S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (336,247,0,0) ∨ k = (336,247,1,0) ∨ k = (336,247,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0336.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2
  · subst k
    have same : P336L247S0O0.box = b := Option.some.inj (sourceP336L247S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0336Block0000.rowP336L247S0O0 p w inside
  · subst k
    have same : P336L247S1O0.box = b := Option.some.inj (sourceP336L247S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0336Block0000.rowP336L247S1O0 p w inside
  · subst k
    have same : P336L247S2O0.box = b := Option.some.inj (sourceP336L247S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0336Block0000.rowP336L247S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0336Block0000
