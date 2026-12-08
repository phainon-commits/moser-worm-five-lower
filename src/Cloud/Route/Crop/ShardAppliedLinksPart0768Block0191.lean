import Cloud.Route.Crop.AppliedLinksPart0768Block0191
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0191
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29109,8,0),P768L29109S8O0.box),((768,29109,11,0),P768L29109S11O0.box),((768,29109,12,0),P768L29109S12O0.box),((768,29111,0,0),P768L29111S0O0.box),((768,29111,5,0),P768L29111S5O0.box),((768,29111,6,0),P768L29111S6O0.box),((768,29111,7,0),P768L29111S7O0.box),((768,29111,8,0),P768L29111S8O0.box),((768,29142,1,0),P768L29142S1O0.box),((768,29142,3,0),P768L29142S3O0.box),((768,29143,4,0),P768L29143S4O0.box),((768,29149,0,0),P768L29149S0O0.box),((768,29149,1,0),P768L29149S1O0.box),((768,29149,2,0),P768L29149S2O0.box),((768,29149,3,0),P768L29149S3O0.box),((768,29202,5,0),P768L29202S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29109S8O0 : source (768,29109,8,0) = some P768L29109S8O0.box := by decide +kernel
theorem sourceP768L29109S11O0 : source (768,29109,11,0) = some P768L29109S11O0.box := by decide +kernel
theorem sourceP768L29109S12O0 : source (768,29109,12,0) = some P768L29109S12O0.box := by decide +kernel
theorem sourceP768L29111S0O0 : source (768,29111,0,0) = some P768L29111S0O0.box := by decide +kernel
theorem sourceP768L29111S5O0 : source (768,29111,5,0) = some P768L29111S5O0.box := by decide +kernel
theorem sourceP768L29111S6O0 : source (768,29111,6,0) = some P768L29111S6O0.box := by decide +kernel
theorem sourceP768L29111S7O0 : source (768,29111,7,0) = some P768L29111S7O0.box := by decide +kernel
theorem sourceP768L29111S8O0 : source (768,29111,8,0) = some P768L29111S8O0.box := by decide +kernel
theorem sourceP768L29142S1O0 : source (768,29142,1,0) = some P768L29142S1O0.box := by decide +kernel
theorem sourceP768L29142S3O0 : source (768,29142,3,0) = some P768L29142S3O0.box := by decide +kernel
theorem sourceP768L29143S4O0 : source (768,29143,4,0) = some P768L29143S4O0.box := by decide +kernel
theorem sourceP768L29149S0O0 : source (768,29149,0,0) = some P768L29149S0O0.box := by decide +kernel
theorem sourceP768L29149S1O0 : source (768,29149,1,0) = some P768L29149S1O0.box := by decide +kernel
theorem sourceP768L29149S2O0 : source (768,29149,2,0) = some P768L29149S2O0.box := by decide +kernel
theorem sourceP768L29149S3O0 : source (768,29149,3,0) = some P768L29149S3O0.box := by decide +kernel
theorem sourceP768L29202S5O0 : source (768,29202,5,0) = some P768L29202S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29109,8,0) ∨ k = (768,29109,11,0) ∨ k = (768,29109,12,0) ∨ k = (768,29111,0,0) ∨ k = (768,29111,5,0) ∨ k = (768,29111,6,0) ∨ k = (768,29111,7,0) ∨ k = (768,29111,8,0) ∨ k = (768,29142,1,0) ∨ k = (768,29142,3,0) ∨ k = (768,29143,4,0) ∨ k = (768,29149,0,0) ∨ k = (768,29149,1,0) ∨ k = (768,29149,2,0) ∨ k = (768,29149,3,0) ∨ k = (768,29202,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29109S8O0.box = b := Option.some.inj (sourceP768L29109S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29109S8O0 p w inside
  · subst k
    have same : P768L29109S11O0.box = b := Option.some.inj (sourceP768L29109S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29109S11O0 p w inside
  · subst k
    have same : P768L29109S12O0.box = b := Option.some.inj (sourceP768L29109S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29109S12O0 p w inside
  · subst k
    have same : P768L29111S0O0.box = b := Option.some.inj (sourceP768L29111S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29111S0O0 p w inside
  · subst k
    have same : P768L29111S5O0.box = b := Option.some.inj (sourceP768L29111S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29111S5O0 p w inside
  · subst k
    have same : P768L29111S6O0.box = b := Option.some.inj (sourceP768L29111S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29111S6O0 p w inside
  · subst k
    have same : P768L29111S7O0.box = b := Option.some.inj (sourceP768L29111S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29111S7O0 p w inside
  · subst k
    have same : P768L29111S8O0.box = b := Option.some.inj (sourceP768L29111S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29111S8O0 p w inside
  · subst k
    have same : P768L29142S1O0.box = b := Option.some.inj (sourceP768L29142S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29142S1O0 p w inside
  · subst k
    have same : P768L29142S3O0.box = b := Option.some.inj (sourceP768L29142S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29142S3O0 p w inside
  · subst k
    have same : P768L29143S4O0.box = b := Option.some.inj (sourceP768L29143S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29143S4O0 p w inside
  · subst k
    have same : P768L29149S0O0.box = b := Option.some.inj (sourceP768L29149S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29149S0O0 p w inside
  · subst k
    have same : P768L29149S1O0.box = b := Option.some.inj (sourceP768L29149S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29149S1O0 p w inside
  · subst k
    have same : P768L29149S2O0.box = b := Option.some.inj (sourceP768L29149S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29149S2O0 p w inside
  · subst k
    have same : P768L29149S3O0.box = b := Option.some.inj (sourceP768L29149S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29149S3O0 p w inside
  · subst k
    have same : P768L29202S5O0.box = b := Option.some.inj (sourceP768L29202S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0191.rowP768L29202S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0191
