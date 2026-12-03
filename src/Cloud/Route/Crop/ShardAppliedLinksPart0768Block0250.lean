import Cloud.Route.Crop.AppliedLinksPart0768Block0250
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0250
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34433,4,0),P768L34433S4O0.box),((768,34433,6,0),P768L34433S6O0.box),((768,34437,3,0),P768L34437S3O0.box),((768,34439,1,0),P768L34439S1O0.box),((768,34451,0,0),P768L34451S0O0.box),((768,34452,0,0),P768L34452S0O0.box),((768,34452,1,0),P768L34452S1O0.box),((768,34455,1,0),P768L34455S1O0.box),((768,34455,4,0),P768L34455S4O0.box),((768,34455,5,0),P768L34455S5O0.box),((768,34456,2,0),P768L34456S2O0.box),((768,34456,3,0),P768L34456S3O0.box),((768,34457,5,0),P768L34457S5O0.box),((768,34457,7,0),P768L34457S7O0.box),((768,34457,9,0),P768L34457S9O0.box),((768,34473,1,0),P768L34473S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34433S4O0 : source (768,34433,4,0) = some P768L34433S4O0.box := by decide +kernel
theorem sourceP768L34433S6O0 : source (768,34433,6,0) = some P768L34433S6O0.box := by decide +kernel
theorem sourceP768L34437S3O0 : source (768,34437,3,0) = some P768L34437S3O0.box := by decide +kernel
theorem sourceP768L34439S1O0 : source (768,34439,1,0) = some P768L34439S1O0.box := by decide +kernel
theorem sourceP768L34451S0O0 : source (768,34451,0,0) = some P768L34451S0O0.box := by decide +kernel
theorem sourceP768L34452S0O0 : source (768,34452,0,0) = some P768L34452S0O0.box := by decide +kernel
theorem sourceP768L34452S1O0 : source (768,34452,1,0) = some P768L34452S1O0.box := by decide +kernel
theorem sourceP768L34455S1O0 : source (768,34455,1,0) = some P768L34455S1O0.box := by decide +kernel
theorem sourceP768L34455S4O0 : source (768,34455,4,0) = some P768L34455S4O0.box := by decide +kernel
theorem sourceP768L34455S5O0 : source (768,34455,5,0) = some P768L34455S5O0.box := by decide +kernel
theorem sourceP768L34456S2O0 : source (768,34456,2,0) = some P768L34456S2O0.box := by decide +kernel
theorem sourceP768L34456S3O0 : source (768,34456,3,0) = some P768L34456S3O0.box := by decide +kernel
theorem sourceP768L34457S5O0 : source (768,34457,5,0) = some P768L34457S5O0.box := by decide +kernel
theorem sourceP768L34457S7O0 : source (768,34457,7,0) = some P768L34457S7O0.box := by decide +kernel
theorem sourceP768L34457S9O0 : source (768,34457,9,0) = some P768L34457S9O0.box := by decide +kernel
theorem sourceP768L34473S1O0 : source (768,34473,1,0) = some P768L34473S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34433,4,0) ∨ k = (768,34433,6,0) ∨ k = (768,34437,3,0) ∨ k = (768,34439,1,0) ∨ k = (768,34451,0,0) ∨ k = (768,34452,0,0) ∨ k = (768,34452,1,0) ∨ k = (768,34455,1,0) ∨ k = (768,34455,4,0) ∨ k = (768,34455,5,0) ∨ k = (768,34456,2,0) ∨ k = (768,34456,3,0) ∨ k = (768,34457,5,0) ∨ k = (768,34457,7,0) ∨ k = (768,34457,9,0) ∨ k = (768,34473,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34433S4O0.box = b := Option.some.inj (sourceP768L34433S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34433S4O0 p w inside
  · subst k
    have same : P768L34433S6O0.box = b := Option.some.inj (sourceP768L34433S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34433S6O0 p w inside
  · subst k
    have same : P768L34437S3O0.box = b := Option.some.inj (sourceP768L34437S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34437S3O0 p w inside
  · subst k
    have same : P768L34439S1O0.box = b := Option.some.inj (sourceP768L34439S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34439S1O0 p w inside
  · subst k
    have same : P768L34451S0O0.box = b := Option.some.inj (sourceP768L34451S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34451S0O0 p w inside
  · subst k
    have same : P768L34452S0O0.box = b := Option.some.inj (sourceP768L34452S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34452S0O0 p w inside
  · subst k
    have same : P768L34452S1O0.box = b := Option.some.inj (sourceP768L34452S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34452S1O0 p w inside
  · subst k
    have same : P768L34455S1O0.box = b := Option.some.inj (sourceP768L34455S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34455S1O0 p w inside
  · subst k
    have same : P768L34455S4O0.box = b := Option.some.inj (sourceP768L34455S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34455S4O0 p w inside
  · subst k
    have same : P768L34455S5O0.box = b := Option.some.inj (sourceP768L34455S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34455S5O0 p w inside
  · subst k
    have same : P768L34456S2O0.box = b := Option.some.inj (sourceP768L34456S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34456S2O0 p w inside
  · subst k
    have same : P768L34456S3O0.box = b := Option.some.inj (sourceP768L34456S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34456S3O0 p w inside
  · subst k
    have same : P768L34457S5O0.box = b := Option.some.inj (sourceP768L34457S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34457S5O0 p w inside
  · subst k
    have same : P768L34457S7O0.box = b := Option.some.inj (sourceP768L34457S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34457S7O0 p w inside
  · subst k
    have same : P768L34457S9O0.box = b := Option.some.inj (sourceP768L34457S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34457S9O0 p w inside
  · subst k
    have same : P768L34473S1O0.box = b := Option.some.inj (sourceP768L34473S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0250.rowP768L34473S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0250
