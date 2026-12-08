import Cloud.Route.Crop.AppliedLinksPart0768Block0200
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0200
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29581,9,0),P768L29581S9O0.box),((768,29581,10,0),P768L29581S10O0.box),((768,29581,11,0),P768L29581S11O0.box),((768,29581,12,0),P768L29581S12O0.box),((768,29583,12,0),P768L29583S12O0.box),((768,29584,12,0),P768L29584S12O0.box),((768,29590,0,0),P768L29590S0O0.box),((768,29590,3,0),P768L29590S3O0.box),((768,29595,0,0),P768L29595S0O0.box),((768,29595,1,0),P768L29595S1O0.box),((768,29595,3,0),P768L29595S3O0.box),((768,29595,5,0),P768L29595S5O0.box),((768,29602,0,0),P768L29602S0O0.box),((768,29604,2,0),P768L29604S2O0.box),((768,29604,3,0),P768L29604S3O0.box),((768,29604,4,0),P768L29604S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29581S9O0 : source (768,29581,9,0) = some P768L29581S9O0.box := by decide +kernel
theorem sourceP768L29581S10O0 : source (768,29581,10,0) = some P768L29581S10O0.box := by decide +kernel
theorem sourceP768L29581S11O0 : source (768,29581,11,0) = some P768L29581S11O0.box := by decide +kernel
theorem sourceP768L29581S12O0 : source (768,29581,12,0) = some P768L29581S12O0.box := by decide +kernel
theorem sourceP768L29583S12O0 : source (768,29583,12,0) = some P768L29583S12O0.box := by decide +kernel
theorem sourceP768L29584S12O0 : source (768,29584,12,0) = some P768L29584S12O0.box := by decide +kernel
theorem sourceP768L29590S0O0 : source (768,29590,0,0) = some P768L29590S0O0.box := by decide +kernel
theorem sourceP768L29590S3O0 : source (768,29590,3,0) = some P768L29590S3O0.box := by decide +kernel
theorem sourceP768L29595S0O0 : source (768,29595,0,0) = some P768L29595S0O0.box := by decide +kernel
theorem sourceP768L29595S1O0 : source (768,29595,1,0) = some P768L29595S1O0.box := by decide +kernel
theorem sourceP768L29595S3O0 : source (768,29595,3,0) = some P768L29595S3O0.box := by decide +kernel
theorem sourceP768L29595S5O0 : source (768,29595,5,0) = some P768L29595S5O0.box := by decide +kernel
theorem sourceP768L29602S0O0 : source (768,29602,0,0) = some P768L29602S0O0.box := by decide +kernel
theorem sourceP768L29604S2O0 : source (768,29604,2,0) = some P768L29604S2O0.box := by decide +kernel
theorem sourceP768L29604S3O0 : source (768,29604,3,0) = some P768L29604S3O0.box := by decide +kernel
theorem sourceP768L29604S4O0 : source (768,29604,4,0) = some P768L29604S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29581,9,0) ∨ k = (768,29581,10,0) ∨ k = (768,29581,11,0) ∨ k = (768,29581,12,0) ∨ k = (768,29583,12,0) ∨ k = (768,29584,12,0) ∨ k = (768,29590,0,0) ∨ k = (768,29590,3,0) ∨ k = (768,29595,0,0) ∨ k = (768,29595,1,0) ∨ k = (768,29595,3,0) ∨ k = (768,29595,5,0) ∨ k = (768,29602,0,0) ∨ k = (768,29604,2,0) ∨ k = (768,29604,3,0) ∨ k = (768,29604,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29581S9O0.box = b := Option.some.inj (sourceP768L29581S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29581S9O0 p w inside
  · subst k
    have same : P768L29581S10O0.box = b := Option.some.inj (sourceP768L29581S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29581S10O0 p w inside
  · subst k
    have same : P768L29581S11O0.box = b := Option.some.inj (sourceP768L29581S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29581S11O0 p w inside
  · subst k
    have same : P768L29581S12O0.box = b := Option.some.inj (sourceP768L29581S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29581S12O0 p w inside
  · subst k
    have same : P768L29583S12O0.box = b := Option.some.inj (sourceP768L29583S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29583S12O0 p w inside
  · subst k
    have same : P768L29584S12O0.box = b := Option.some.inj (sourceP768L29584S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29584S12O0 p w inside
  · subst k
    have same : P768L29590S0O0.box = b := Option.some.inj (sourceP768L29590S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29590S0O0 p w inside
  · subst k
    have same : P768L29590S3O0.box = b := Option.some.inj (sourceP768L29590S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29590S3O0 p w inside
  · subst k
    have same : P768L29595S0O0.box = b := Option.some.inj (sourceP768L29595S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29595S0O0 p w inside
  · subst k
    have same : P768L29595S1O0.box = b := Option.some.inj (sourceP768L29595S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29595S1O0 p w inside
  · subst k
    have same : P768L29595S3O0.box = b := Option.some.inj (sourceP768L29595S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29595S3O0 p w inside
  · subst k
    have same : P768L29595S5O0.box = b := Option.some.inj (sourceP768L29595S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29595S5O0 p w inside
  · subst k
    have same : P768L29602S0O0.box = b := Option.some.inj (sourceP768L29602S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29602S0O0 p w inside
  · subst k
    have same : P768L29604S2O0.box = b := Option.some.inj (sourceP768L29604S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29604S2O0 p w inside
  · subst k
    have same : P768L29604S3O0.box = b := Option.some.inj (sourceP768L29604S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29604S3O0 p w inside
  · subst k
    have same : P768L29604S4O0.box = b := Option.some.inj (sourceP768L29604S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0200.rowP768L29604S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0200
