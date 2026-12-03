import Cloud.Route.Crop.AppliedLinksPart0768Block0061
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0061
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26218,6,0),P768L26218S6O0.box),((768,26225,2,0),P768L26225S2O0.box),((768,26226,0,0),P768L26226S0O0.box),((768,26226,1,0),P768L26226S1O0.box),((768,26227,0,0),P768L26227S0O0.box),((768,26227,1,0),P768L26227S1O0.box),((768,26237,0,0),P768L26237S0O0.box),((768,26237,1,0),P768L26237S1O0.box),((768,26248,0,0),P768L26248S0O0.box),((768,26250,1,0),P768L26250S1O0.box),((768,26254,2,0),P768L26254S2O0.box),((768,26254,5,0),P768L26254S5O0.box),((768,26259,1,0),P768L26259S1O0.box),((768,26259,3,0),P768L26259S3O0.box),((768,26260,0,0),P768L26260S0O0.box),((768,26260,1,0),P768L26260S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26218S6O0 : source (768,26218,6,0) = some P768L26218S6O0.box := by decide +kernel
theorem sourceP768L26225S2O0 : source (768,26225,2,0) = some P768L26225S2O0.box := by decide +kernel
theorem sourceP768L26226S0O0 : source (768,26226,0,0) = some P768L26226S0O0.box := by decide +kernel
theorem sourceP768L26226S1O0 : source (768,26226,1,0) = some P768L26226S1O0.box := by decide +kernel
theorem sourceP768L26227S0O0 : source (768,26227,0,0) = some P768L26227S0O0.box := by decide +kernel
theorem sourceP768L26227S1O0 : source (768,26227,1,0) = some P768L26227S1O0.box := by decide +kernel
theorem sourceP768L26237S0O0 : source (768,26237,0,0) = some P768L26237S0O0.box := by decide +kernel
theorem sourceP768L26237S1O0 : source (768,26237,1,0) = some P768L26237S1O0.box := by decide +kernel
theorem sourceP768L26248S0O0 : source (768,26248,0,0) = some P768L26248S0O0.box := by decide +kernel
theorem sourceP768L26250S1O0 : source (768,26250,1,0) = some P768L26250S1O0.box := by decide +kernel
theorem sourceP768L26254S2O0 : source (768,26254,2,0) = some P768L26254S2O0.box := by decide +kernel
theorem sourceP768L26254S5O0 : source (768,26254,5,0) = some P768L26254S5O0.box := by decide +kernel
theorem sourceP768L26259S1O0 : source (768,26259,1,0) = some P768L26259S1O0.box := by decide +kernel
theorem sourceP768L26259S3O0 : source (768,26259,3,0) = some P768L26259S3O0.box := by decide +kernel
theorem sourceP768L26260S0O0 : source (768,26260,0,0) = some P768L26260S0O0.box := by decide +kernel
theorem sourceP768L26260S1O0 : source (768,26260,1,0) = some P768L26260S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26218,6,0) ∨ k = (768,26225,2,0) ∨ k = (768,26226,0,0) ∨ k = (768,26226,1,0) ∨ k = (768,26227,0,0) ∨ k = (768,26227,1,0) ∨ k = (768,26237,0,0) ∨ k = (768,26237,1,0) ∨ k = (768,26248,0,0) ∨ k = (768,26250,1,0) ∨ k = (768,26254,2,0) ∨ k = (768,26254,5,0) ∨ k = (768,26259,1,0) ∨ k = (768,26259,3,0) ∨ k = (768,26260,0,0) ∨ k = (768,26260,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26218S6O0.box = b := Option.some.inj (sourceP768L26218S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26218S6O0 p w inside
  · subst k
    have same : P768L26225S2O0.box = b := Option.some.inj (sourceP768L26225S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26225S2O0 p w inside
  · subst k
    have same : P768L26226S0O0.box = b := Option.some.inj (sourceP768L26226S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26226S0O0 p w inside
  · subst k
    have same : P768L26226S1O0.box = b := Option.some.inj (sourceP768L26226S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26226S1O0 p w inside
  · subst k
    have same : P768L26227S0O0.box = b := Option.some.inj (sourceP768L26227S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26227S0O0 p w inside
  · subst k
    have same : P768L26227S1O0.box = b := Option.some.inj (sourceP768L26227S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26227S1O0 p w inside
  · subst k
    have same : P768L26237S0O0.box = b := Option.some.inj (sourceP768L26237S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26237S0O0 p w inside
  · subst k
    have same : P768L26237S1O0.box = b := Option.some.inj (sourceP768L26237S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26237S1O0 p w inside
  · subst k
    have same : P768L26248S0O0.box = b := Option.some.inj (sourceP768L26248S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26248S0O0 p w inside
  · subst k
    have same : P768L26250S1O0.box = b := Option.some.inj (sourceP768L26250S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26250S1O0 p w inside
  · subst k
    have same : P768L26254S2O0.box = b := Option.some.inj (sourceP768L26254S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26254S2O0 p w inside
  · subst k
    have same : P768L26254S5O0.box = b := Option.some.inj (sourceP768L26254S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26254S5O0 p w inside
  · subst k
    have same : P768L26259S1O0.box = b := Option.some.inj (sourceP768L26259S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26259S1O0 p w inside
  · subst k
    have same : P768L26259S3O0.box = b := Option.some.inj (sourceP768L26259S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26259S3O0 p w inside
  · subst k
    have same : P768L26260S0O0.box = b := Option.some.inj (sourceP768L26260S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26260S0O0 p w inside
  · subst k
    have same : P768L26260S1O0.box = b := Option.some.inj (sourceP768L26260S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0061.rowP768L26260S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0061
