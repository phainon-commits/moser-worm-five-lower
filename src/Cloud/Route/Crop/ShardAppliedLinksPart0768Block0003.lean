import Cloud.Route.Crop.AppliedLinksPart0768Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,1985,3,0),P768L1985S3O0.box),((768,1994,0,0),P768L1994S0O0.box),((768,1994,5,0),P768L1994S5O0.box),((768,1999,0,0),P768L1999S0O0.box),((768,1999,5,0),P768L1999S5O0.box),((768,2005,0,0),P768L2005S0O0.box),((768,2005,1,0),P768L2005S1O0.box),((768,2054,1,0),P768L2054S1O0.box),((768,2054,3,0),P768L2054S3O0.box),((768,2054,4,0),P768L2054S4O0.box),((768,2055,1,0),P768L2055S1O0.box),((768,2055,2,0),P768L2055S2O0.box),((768,2061,0,0),P768L2061S0O0.box),((768,2061,1,0),P768L2061S1O0.box),((768,2076,0,0),P768L2076S0O0.box),((768,2076,1,0),P768L2076S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L1985S3O0 : source (768,1985,3,0) = some P768L1985S3O0.box := by decide +kernel
theorem sourceP768L1994S0O0 : source (768,1994,0,0) = some P768L1994S0O0.box := by decide +kernel
theorem sourceP768L1994S5O0 : source (768,1994,5,0) = some P768L1994S5O0.box := by decide +kernel
theorem sourceP768L1999S0O0 : source (768,1999,0,0) = some P768L1999S0O0.box := by decide +kernel
theorem sourceP768L1999S5O0 : source (768,1999,5,0) = some P768L1999S5O0.box := by decide +kernel
theorem sourceP768L2005S0O0 : source (768,2005,0,0) = some P768L2005S0O0.box := by decide +kernel
theorem sourceP768L2005S1O0 : source (768,2005,1,0) = some P768L2005S1O0.box := by decide +kernel
theorem sourceP768L2054S1O0 : source (768,2054,1,0) = some P768L2054S1O0.box := by decide +kernel
theorem sourceP768L2054S3O0 : source (768,2054,3,0) = some P768L2054S3O0.box := by decide +kernel
theorem sourceP768L2054S4O0 : source (768,2054,4,0) = some P768L2054S4O0.box := by decide +kernel
theorem sourceP768L2055S1O0 : source (768,2055,1,0) = some P768L2055S1O0.box := by decide +kernel
theorem sourceP768L2055S2O0 : source (768,2055,2,0) = some P768L2055S2O0.box := by decide +kernel
theorem sourceP768L2061S0O0 : source (768,2061,0,0) = some P768L2061S0O0.box := by decide +kernel
theorem sourceP768L2061S1O0 : source (768,2061,1,0) = some P768L2061S1O0.box := by decide +kernel
theorem sourceP768L2076S0O0 : source (768,2076,0,0) = some P768L2076S0O0.box := by decide +kernel
theorem sourceP768L2076S1O0 : source (768,2076,1,0) = some P768L2076S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,1985,3,0) ∨ k = (768,1994,0,0) ∨ k = (768,1994,5,0) ∨ k = (768,1999,0,0) ∨ k = (768,1999,5,0) ∨ k = (768,2005,0,0) ∨ k = (768,2005,1,0) ∨ k = (768,2054,1,0) ∨ k = (768,2054,3,0) ∨ k = (768,2054,4,0) ∨ k = (768,2055,1,0) ∨ k = (768,2055,2,0) ∨ k = (768,2061,0,0) ∨ k = (768,2061,1,0) ∨ k = (768,2076,0,0) ∨ k = (768,2076,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L1985S3O0.box = b := Option.some.inj (sourceP768L1985S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L1985S3O0 p w inside
  · subst k
    have same : P768L1994S0O0.box = b := Option.some.inj (sourceP768L1994S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L1994S0O0 p w inside
  · subst k
    have same : P768L1994S5O0.box = b := Option.some.inj (sourceP768L1994S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L1994S5O0 p w inside
  · subst k
    have same : P768L1999S0O0.box = b := Option.some.inj (sourceP768L1999S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L1999S0O0 p w inside
  · subst k
    have same : P768L1999S5O0.box = b := Option.some.inj (sourceP768L1999S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L1999S5O0 p w inside
  · subst k
    have same : P768L2005S0O0.box = b := Option.some.inj (sourceP768L2005S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2005S0O0 p w inside
  · subst k
    have same : P768L2005S1O0.box = b := Option.some.inj (sourceP768L2005S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2005S1O0 p w inside
  · subst k
    have same : P768L2054S1O0.box = b := Option.some.inj (sourceP768L2054S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2054S1O0 p w inside
  · subst k
    have same : P768L2054S3O0.box = b := Option.some.inj (sourceP768L2054S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2054S3O0 p w inside
  · subst k
    have same : P768L2054S4O0.box = b := Option.some.inj (sourceP768L2054S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2054S4O0 p w inside
  · subst k
    have same : P768L2055S1O0.box = b := Option.some.inj (sourceP768L2055S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2055S1O0 p w inside
  · subst k
    have same : P768L2055S2O0.box = b := Option.some.inj (sourceP768L2055S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2055S2O0 p w inside
  · subst k
    have same : P768L2061S0O0.box = b := Option.some.inj (sourceP768L2061S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2061S0O0 p w inside
  · subst k
    have same : P768L2061S1O0.box = b := Option.some.inj (sourceP768L2061S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2061S1O0 p w inside
  · subst k
    have same : P768L2076S0O0.box = b := Option.some.inj (sourceP768L2076S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2076S0O0 p w inside
  · subst k
    have same : P768L2076S1O0.box = b := Option.some.inj (sourceP768L2076S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0003.rowP768L2076S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0003
