import Cloud.Route.Crop.AppliedLinksPart0768Block0054
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0054
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,24377,9,0),P768L24377S9O0.box),((768,24379,6,0),P768L24379S6O0.box),((768,24379,7,0),P768L24379S7O0.box),((768,24379,8,0),P768L24379S8O0.box),((768,24379,9,0),P768L24379S9O0.box),((768,24407,0,0),P768L24407S0O0.box),((768,24457,0,0),P768L24457S0O0.box),((768,24457,2,0),P768L24457S2O0.box),((768,24457,3,0),P768L24457S3O0.box),((768,24457,5,0),P768L24457S5O0.box),((768,24457,6,0),P768L24457S6O0.box),((768,24862,0,0),P768L24862S0O0.box),((768,24862,1,0),P768L24862S1O0.box),((768,25175,0,0),P768L25175S0O0.box),((768,25421,1,0),P768L25421S1O0.box),((768,25421,5,0),P768L25421S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L24377S9O0 : source (768,24377,9,0) = some P768L24377S9O0.box := by decide +kernel
theorem sourceP768L24379S6O0 : source (768,24379,6,0) = some P768L24379S6O0.box := by decide +kernel
theorem sourceP768L24379S7O0 : source (768,24379,7,0) = some P768L24379S7O0.box := by decide +kernel
theorem sourceP768L24379S8O0 : source (768,24379,8,0) = some P768L24379S8O0.box := by decide +kernel
theorem sourceP768L24379S9O0 : source (768,24379,9,0) = some P768L24379S9O0.box := by decide +kernel
theorem sourceP768L24407S0O0 : source (768,24407,0,0) = some P768L24407S0O0.box := by decide +kernel
theorem sourceP768L24457S0O0 : source (768,24457,0,0) = some P768L24457S0O0.box := by decide +kernel
theorem sourceP768L24457S2O0 : source (768,24457,2,0) = some P768L24457S2O0.box := by decide +kernel
theorem sourceP768L24457S3O0 : source (768,24457,3,0) = some P768L24457S3O0.box := by decide +kernel
theorem sourceP768L24457S5O0 : source (768,24457,5,0) = some P768L24457S5O0.box := by decide +kernel
theorem sourceP768L24457S6O0 : source (768,24457,6,0) = some P768L24457S6O0.box := by decide +kernel
theorem sourceP768L24862S0O0 : source (768,24862,0,0) = some P768L24862S0O0.box := by decide +kernel
theorem sourceP768L24862S1O0 : source (768,24862,1,0) = some P768L24862S1O0.box := by decide +kernel
theorem sourceP768L25175S0O0 : source (768,25175,0,0) = some P768L25175S0O0.box := by decide +kernel
theorem sourceP768L25421S1O0 : source (768,25421,1,0) = some P768L25421S1O0.box := by decide +kernel
theorem sourceP768L25421S5O0 : source (768,25421,5,0) = some P768L25421S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,24377,9,0) ∨ k = (768,24379,6,0) ∨ k = (768,24379,7,0) ∨ k = (768,24379,8,0) ∨ k = (768,24379,9,0) ∨ k = (768,24407,0,0) ∨ k = (768,24457,0,0) ∨ k = (768,24457,2,0) ∨ k = (768,24457,3,0) ∨ k = (768,24457,5,0) ∨ k = (768,24457,6,0) ∨ k = (768,24862,0,0) ∨ k = (768,24862,1,0) ∨ k = (768,25175,0,0) ∨ k = (768,25421,1,0) ∨ k = (768,25421,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L24377S9O0.box = b := Option.some.inj (sourceP768L24377S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24377S9O0 p w inside
  · subst k
    have same : P768L24379S6O0.box = b := Option.some.inj (sourceP768L24379S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24379S6O0 p w inside
  · subst k
    have same : P768L24379S7O0.box = b := Option.some.inj (sourceP768L24379S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24379S7O0 p w inside
  · subst k
    have same : P768L24379S8O0.box = b := Option.some.inj (sourceP768L24379S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24379S8O0 p w inside
  · subst k
    have same : P768L24379S9O0.box = b := Option.some.inj (sourceP768L24379S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24379S9O0 p w inside
  · subst k
    have same : P768L24407S0O0.box = b := Option.some.inj (sourceP768L24407S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24407S0O0 p w inside
  · subst k
    have same : P768L24457S0O0.box = b := Option.some.inj (sourceP768L24457S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24457S0O0 p w inside
  · subst k
    have same : P768L24457S2O0.box = b := Option.some.inj (sourceP768L24457S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24457S2O0 p w inside
  · subst k
    have same : P768L24457S3O0.box = b := Option.some.inj (sourceP768L24457S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24457S3O0 p w inside
  · subst k
    have same : P768L24457S5O0.box = b := Option.some.inj (sourceP768L24457S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24457S5O0 p w inside
  · subst k
    have same : P768L24457S6O0.box = b := Option.some.inj (sourceP768L24457S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24457S6O0 p w inside
  · subst k
    have same : P768L24862S0O0.box = b := Option.some.inj (sourceP768L24862S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24862S0O0 p w inside
  · subst k
    have same : P768L24862S1O0.box = b := Option.some.inj (sourceP768L24862S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L24862S1O0 p w inside
  · subst k
    have same : P768L25175S0O0.box = b := Option.some.inj (sourceP768L25175S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L25175S0O0 p w inside
  · subst k
    have same : P768L25421S1O0.box = b := Option.some.inj (sourceP768L25421S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L25421S1O0 p w inside
  · subst k
    have same : P768L25421S5O0.box = b := Option.some.inj (sourceP768L25421S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0054.rowP768L25421S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0054
