import Cloud.Route.Crop.AppliedLinksPart0768Block0046
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23299,3,0),P768L23299S3O0.box),((768,23299,4,0),P768L23299S4O0.box),((768,23299,5,0),P768L23299S5O0.box),((768,23299,6,0),P768L23299S6O0.box),((768,23309,0,0),P768L23309S0O0.box),((768,23309,6,0),P768L23309S6O0.box),((768,23333,0,0),P768L23333S0O0.box),((768,23333,1,0),P768L23333S1O0.box),((768,23333,2,0),P768L23333S2O0.box),((768,23333,3,0),P768L23333S3O0.box),((768,23333,4,0),P768L23333S4O0.box),((768,23333,5,0),P768L23333S5O0.box),((768,23333,6,0),P768L23333S6O0.box),((768,23333,8,0),P768L23333S8O0.box),((768,23333,9,0),P768L23333S9O0.box),((768,23333,12,0),P768L23333S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23299S3O0 : source (768,23299,3,0) = some P768L23299S3O0.box := by decide +kernel
theorem sourceP768L23299S4O0 : source (768,23299,4,0) = some P768L23299S4O0.box := by decide +kernel
theorem sourceP768L23299S5O0 : source (768,23299,5,0) = some P768L23299S5O0.box := by decide +kernel
theorem sourceP768L23299S6O0 : source (768,23299,6,0) = some P768L23299S6O0.box := by decide +kernel
theorem sourceP768L23309S0O0 : source (768,23309,0,0) = some P768L23309S0O0.box := by decide +kernel
theorem sourceP768L23309S6O0 : source (768,23309,6,0) = some P768L23309S6O0.box := by decide +kernel
theorem sourceP768L23333S0O0 : source (768,23333,0,0) = some P768L23333S0O0.box := by decide +kernel
theorem sourceP768L23333S1O0 : source (768,23333,1,0) = some P768L23333S1O0.box := by decide +kernel
theorem sourceP768L23333S2O0 : source (768,23333,2,0) = some P768L23333S2O0.box := by decide +kernel
theorem sourceP768L23333S3O0 : source (768,23333,3,0) = some P768L23333S3O0.box := by decide +kernel
theorem sourceP768L23333S4O0 : source (768,23333,4,0) = some P768L23333S4O0.box := by decide +kernel
theorem sourceP768L23333S5O0 : source (768,23333,5,0) = some P768L23333S5O0.box := by decide +kernel
theorem sourceP768L23333S6O0 : source (768,23333,6,0) = some P768L23333S6O0.box := by decide +kernel
theorem sourceP768L23333S8O0 : source (768,23333,8,0) = some P768L23333S8O0.box := by decide +kernel
theorem sourceP768L23333S9O0 : source (768,23333,9,0) = some P768L23333S9O0.box := by decide +kernel
theorem sourceP768L23333S12O0 : source (768,23333,12,0) = some P768L23333S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23299,3,0) ∨ k = (768,23299,4,0) ∨ k = (768,23299,5,0) ∨ k = (768,23299,6,0) ∨ k = (768,23309,0,0) ∨ k = (768,23309,6,0) ∨ k = (768,23333,0,0) ∨ k = (768,23333,1,0) ∨ k = (768,23333,2,0) ∨ k = (768,23333,3,0) ∨ k = (768,23333,4,0) ∨ k = (768,23333,5,0) ∨ k = (768,23333,6,0) ∨ k = (768,23333,8,0) ∨ k = (768,23333,9,0) ∨ k = (768,23333,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23299S3O0.box = b := Option.some.inj (sourceP768L23299S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23299S3O0 p w inside
  · subst k
    have same : P768L23299S4O0.box = b := Option.some.inj (sourceP768L23299S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23299S4O0 p w inside
  · subst k
    have same : P768L23299S5O0.box = b := Option.some.inj (sourceP768L23299S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23299S5O0 p w inside
  · subst k
    have same : P768L23299S6O0.box = b := Option.some.inj (sourceP768L23299S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23299S6O0 p w inside
  · subst k
    have same : P768L23309S0O0.box = b := Option.some.inj (sourceP768L23309S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23309S0O0 p w inside
  · subst k
    have same : P768L23309S6O0.box = b := Option.some.inj (sourceP768L23309S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23309S6O0 p w inside
  · subst k
    have same : P768L23333S0O0.box = b := Option.some.inj (sourceP768L23333S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23333S0O0 p w inside
  · subst k
    have same : P768L23333S1O0.box = b := Option.some.inj (sourceP768L23333S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23333S1O0 p w inside
  · subst k
    have same : P768L23333S2O0.box = b := Option.some.inj (sourceP768L23333S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23333S2O0 p w inside
  · subst k
    have same : P768L23333S3O0.box = b := Option.some.inj (sourceP768L23333S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23333S3O0 p w inside
  · subst k
    have same : P768L23333S4O0.box = b := Option.some.inj (sourceP768L23333S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23333S4O0 p w inside
  · subst k
    have same : P768L23333S5O0.box = b := Option.some.inj (sourceP768L23333S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23333S5O0 p w inside
  · subst k
    have same : P768L23333S6O0.box = b := Option.some.inj (sourceP768L23333S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23333S6O0 p w inside
  · subst k
    have same : P768L23333S8O0.box = b := Option.some.inj (sourceP768L23333S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23333S8O0 p w inside
  · subst k
    have same : P768L23333S9O0.box = b := Option.some.inj (sourceP768L23333S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23333S9O0 p w inside
  · subst k
    have same : P768L23333S12O0.box = b := Option.some.inj (sourceP768L23333S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0046.rowP768L23333S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0046
