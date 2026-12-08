import Cloud.Route.Crop.AppliedLinksPart0768Block0287
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0287
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35685,3,0),P768L35685S3O0.box),((768,35685,4,0),P768L35685S4O0.box),((768,35710,1,0),P768L35710S1O0.box),((768,35710,2,0),P768L35710S2O0.box),((768,35710,4,0),P768L35710S4O0.box),((768,35710,5,0),P768L35710S5O0.box),((768,35711,1,0),P768L35711S1O0.box),((768,35711,2,0),P768L35711S2O0.box),((768,35711,4,0),P768L35711S4O0.box),((768,35756,1,0),P768L35756S1O0.box),((768,35827,5,0),P768L35827S5O0.box),((768,35827,8,0),P768L35827S8O0.box),((768,35830,1,0),P768L35830S1O0.box),((768,35832,0,0),P768L35832S0O0.box),((768,35832,2,0),P768L35832S2O0.box),((768,35832,4,0),P768L35832S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35685S3O0 : source (768,35685,3,0) = some P768L35685S3O0.box := by decide +kernel
theorem sourceP768L35685S4O0 : source (768,35685,4,0) = some P768L35685S4O0.box := by decide +kernel
theorem sourceP768L35710S1O0 : source (768,35710,1,0) = some P768L35710S1O0.box := by decide +kernel
theorem sourceP768L35710S2O0 : source (768,35710,2,0) = some P768L35710S2O0.box := by decide +kernel
theorem sourceP768L35710S4O0 : source (768,35710,4,0) = some P768L35710S4O0.box := by decide +kernel
theorem sourceP768L35710S5O0 : source (768,35710,5,0) = some P768L35710S5O0.box := by decide +kernel
theorem sourceP768L35711S1O0 : source (768,35711,1,0) = some P768L35711S1O0.box := by decide +kernel
theorem sourceP768L35711S2O0 : source (768,35711,2,0) = some P768L35711S2O0.box := by decide +kernel
theorem sourceP768L35711S4O0 : source (768,35711,4,0) = some P768L35711S4O0.box := by decide +kernel
theorem sourceP768L35756S1O0 : source (768,35756,1,0) = some P768L35756S1O0.box := by decide +kernel
theorem sourceP768L35827S5O0 : source (768,35827,5,0) = some P768L35827S5O0.box := by decide +kernel
theorem sourceP768L35827S8O0 : source (768,35827,8,0) = some P768L35827S8O0.box := by decide +kernel
theorem sourceP768L35830S1O0 : source (768,35830,1,0) = some P768L35830S1O0.box := by decide +kernel
theorem sourceP768L35832S0O0 : source (768,35832,0,0) = some P768L35832S0O0.box := by decide +kernel
theorem sourceP768L35832S2O0 : source (768,35832,2,0) = some P768L35832S2O0.box := by decide +kernel
theorem sourceP768L35832S4O0 : source (768,35832,4,0) = some P768L35832S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35685,3,0) ∨ k = (768,35685,4,0) ∨ k = (768,35710,1,0) ∨ k = (768,35710,2,0) ∨ k = (768,35710,4,0) ∨ k = (768,35710,5,0) ∨ k = (768,35711,1,0) ∨ k = (768,35711,2,0) ∨ k = (768,35711,4,0) ∨ k = (768,35756,1,0) ∨ k = (768,35827,5,0) ∨ k = (768,35827,8,0) ∨ k = (768,35830,1,0) ∨ k = (768,35832,0,0) ∨ k = (768,35832,2,0) ∨ k = (768,35832,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35685S3O0.box = b := Option.some.inj (sourceP768L35685S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35685S3O0 p w inside
  · subst k
    have same : P768L35685S4O0.box = b := Option.some.inj (sourceP768L35685S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35685S4O0 p w inside
  · subst k
    have same : P768L35710S1O0.box = b := Option.some.inj (sourceP768L35710S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35710S1O0 p w inside
  · subst k
    have same : P768L35710S2O0.box = b := Option.some.inj (sourceP768L35710S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35710S2O0 p w inside
  · subst k
    have same : P768L35710S4O0.box = b := Option.some.inj (sourceP768L35710S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35710S4O0 p w inside
  · subst k
    have same : P768L35710S5O0.box = b := Option.some.inj (sourceP768L35710S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35710S5O0 p w inside
  · subst k
    have same : P768L35711S1O0.box = b := Option.some.inj (sourceP768L35711S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35711S1O0 p w inside
  · subst k
    have same : P768L35711S2O0.box = b := Option.some.inj (sourceP768L35711S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35711S2O0 p w inside
  · subst k
    have same : P768L35711S4O0.box = b := Option.some.inj (sourceP768L35711S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35711S4O0 p w inside
  · subst k
    have same : P768L35756S1O0.box = b := Option.some.inj (sourceP768L35756S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35756S1O0 p w inside
  · subst k
    have same : P768L35827S5O0.box = b := Option.some.inj (sourceP768L35827S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35827S5O0 p w inside
  · subst k
    have same : P768L35827S8O0.box = b := Option.some.inj (sourceP768L35827S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35827S8O0 p w inside
  · subst k
    have same : P768L35830S1O0.box = b := Option.some.inj (sourceP768L35830S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35830S1O0 p w inside
  · subst k
    have same : P768L35832S0O0.box = b := Option.some.inj (sourceP768L35832S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35832S0O0 p w inside
  · subst k
    have same : P768L35832S2O0.box = b := Option.some.inj (sourceP768L35832S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35832S2O0 p w inside
  · subst k
    have same : P768L35832S4O0.box = b := Option.some.inj (sourceP768L35832S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0287.rowP768L35832S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0287
