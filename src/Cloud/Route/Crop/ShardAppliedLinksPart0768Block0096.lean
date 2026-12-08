import Cloud.Route.Crop.AppliedLinksPart0768Block0096
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0096
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27457,20,0),P768L27457S20O0.box),((768,27457,24,0),P768L27457S24O0.box),((768,27457,26,0),P768L27457S26O0.box),((768,27457,40,0),P768L27457S40O0.box),((768,27459,6,0),P768L27459S6O0.box),((768,27459,7,0),P768L27459S7O0.box),((768,27459,11,0),P768L27459S11O0.box),((768,27463,3,0),P768L27463S3O0.box),((768,27463,4,0),P768L27463S4O0.box),((768,27463,9,0),P768L27463S9O0.box),((768,27463,10,0),P768L27463S10O0.box),((768,27463,11,0),P768L27463S11O0.box),((768,27463,16,0),P768L27463S16O0.box),((768,27466,1,0),P768L27466S1O0.box),((768,27466,2,0),P768L27466S2O0.box),((768,27466,4,0),P768L27466S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27457S20O0 : source (768,27457,20,0) = some P768L27457S20O0.box := by decide +kernel
theorem sourceP768L27457S24O0 : source (768,27457,24,0) = some P768L27457S24O0.box := by decide +kernel
theorem sourceP768L27457S26O0 : source (768,27457,26,0) = some P768L27457S26O0.box := by decide +kernel
theorem sourceP768L27457S40O0 : source (768,27457,40,0) = some P768L27457S40O0.box := by decide +kernel
theorem sourceP768L27459S6O0 : source (768,27459,6,0) = some P768L27459S6O0.box := by decide +kernel
theorem sourceP768L27459S7O0 : source (768,27459,7,0) = some P768L27459S7O0.box := by decide +kernel
theorem sourceP768L27459S11O0 : source (768,27459,11,0) = some P768L27459S11O0.box := by decide +kernel
theorem sourceP768L27463S3O0 : source (768,27463,3,0) = some P768L27463S3O0.box := by decide +kernel
theorem sourceP768L27463S4O0 : source (768,27463,4,0) = some P768L27463S4O0.box := by decide +kernel
theorem sourceP768L27463S9O0 : source (768,27463,9,0) = some P768L27463S9O0.box := by decide +kernel
theorem sourceP768L27463S10O0 : source (768,27463,10,0) = some P768L27463S10O0.box := by decide +kernel
theorem sourceP768L27463S11O0 : source (768,27463,11,0) = some P768L27463S11O0.box := by decide +kernel
theorem sourceP768L27463S16O0 : source (768,27463,16,0) = some P768L27463S16O0.box := by decide +kernel
theorem sourceP768L27466S1O0 : source (768,27466,1,0) = some P768L27466S1O0.box := by decide +kernel
theorem sourceP768L27466S2O0 : source (768,27466,2,0) = some P768L27466S2O0.box := by decide +kernel
theorem sourceP768L27466S4O0 : source (768,27466,4,0) = some P768L27466S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27457,20,0) ∨ k = (768,27457,24,0) ∨ k = (768,27457,26,0) ∨ k = (768,27457,40,0) ∨ k = (768,27459,6,0) ∨ k = (768,27459,7,0) ∨ k = (768,27459,11,0) ∨ k = (768,27463,3,0) ∨ k = (768,27463,4,0) ∨ k = (768,27463,9,0) ∨ k = (768,27463,10,0) ∨ k = (768,27463,11,0) ∨ k = (768,27463,16,0) ∨ k = (768,27466,1,0) ∨ k = (768,27466,2,0) ∨ k = (768,27466,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27457S20O0.box = b := Option.some.inj (sourceP768L27457S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27457S20O0 p w inside
  · subst k
    have same : P768L27457S24O0.box = b := Option.some.inj (sourceP768L27457S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27457S24O0 p w inside
  · subst k
    have same : P768L27457S26O0.box = b := Option.some.inj (sourceP768L27457S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27457S26O0 p w inside
  · subst k
    have same : P768L27457S40O0.box = b := Option.some.inj (sourceP768L27457S40O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27457S40O0 p w inside
  · subst k
    have same : P768L27459S6O0.box = b := Option.some.inj (sourceP768L27459S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27459S6O0 p w inside
  · subst k
    have same : P768L27459S7O0.box = b := Option.some.inj (sourceP768L27459S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27459S7O0 p w inside
  · subst k
    have same : P768L27459S11O0.box = b := Option.some.inj (sourceP768L27459S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27459S11O0 p w inside
  · subst k
    have same : P768L27463S3O0.box = b := Option.some.inj (sourceP768L27463S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27463S3O0 p w inside
  · subst k
    have same : P768L27463S4O0.box = b := Option.some.inj (sourceP768L27463S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27463S4O0 p w inside
  · subst k
    have same : P768L27463S9O0.box = b := Option.some.inj (sourceP768L27463S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27463S9O0 p w inside
  · subst k
    have same : P768L27463S10O0.box = b := Option.some.inj (sourceP768L27463S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27463S10O0 p w inside
  · subst k
    have same : P768L27463S11O0.box = b := Option.some.inj (sourceP768L27463S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27463S11O0 p w inside
  · subst k
    have same : P768L27463S16O0.box = b := Option.some.inj (sourceP768L27463S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27463S16O0 p w inside
  · subst k
    have same : P768L27466S1O0.box = b := Option.some.inj (sourceP768L27466S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27466S1O0 p w inside
  · subst k
    have same : P768L27466S2O0.box = b := Option.some.inj (sourceP768L27466S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27466S2O0 p w inside
  · subst k
    have same : P768L27466S4O0.box = b := Option.some.inj (sourceP768L27466S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0096.rowP768L27466S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0096
