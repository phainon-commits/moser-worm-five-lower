import Cloud.Route.Crop.AppliedLinksPart0784Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,10242,1,0),P784L10242S1O0.box),((784,10264,0,0),P784L10264S0O0.box),((784,10264,2,0),P784L10264S2O0.box),((784,10295,4,0),P784L10295S4O0.box),((784,10295,5,0),P784L10295S5O0.box),((784,10358,0,0),P784L10358S0O0.box),((784,10549,1,0),P784L10549S1O0.box),((784,10551,0,0),P784L10551S0O0.box),((784,10551,1,0),P784L10551S1O0.box),((784,10551,3,0),P784L10551S3O0.box),((784,10551,4,0),P784L10551S4O0.box),((784,10589,0,0),P784L10589S0O0.box),((784,10589,1,0),P784L10589S1O0.box),((784,10590,0,0),P784L10590S0O0.box),((784,10590,2,0),P784L10590S2O0.box),((784,10590,5,0),P784L10590S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L10242S1O0 : source (784,10242,1,0) = some P784L10242S1O0.box := by decide +kernel
theorem sourceP784L10264S0O0 : source (784,10264,0,0) = some P784L10264S0O0.box := by decide +kernel
theorem sourceP784L10264S2O0 : source (784,10264,2,0) = some P784L10264S2O0.box := by decide +kernel
theorem sourceP784L10295S4O0 : source (784,10295,4,0) = some P784L10295S4O0.box := by decide +kernel
theorem sourceP784L10295S5O0 : source (784,10295,5,0) = some P784L10295S5O0.box := by decide +kernel
theorem sourceP784L10358S0O0 : source (784,10358,0,0) = some P784L10358S0O0.box := by decide +kernel
theorem sourceP784L10549S1O0 : source (784,10549,1,0) = some P784L10549S1O0.box := by decide +kernel
theorem sourceP784L10551S0O0 : source (784,10551,0,0) = some P784L10551S0O0.box := by decide +kernel
theorem sourceP784L10551S1O0 : source (784,10551,1,0) = some P784L10551S1O0.box := by decide +kernel
theorem sourceP784L10551S3O0 : source (784,10551,3,0) = some P784L10551S3O0.box := by decide +kernel
theorem sourceP784L10551S4O0 : source (784,10551,4,0) = some P784L10551S4O0.box := by decide +kernel
theorem sourceP784L10589S0O0 : source (784,10589,0,0) = some P784L10589S0O0.box := by decide +kernel
theorem sourceP784L10589S1O0 : source (784,10589,1,0) = some P784L10589S1O0.box := by decide +kernel
theorem sourceP784L10590S0O0 : source (784,10590,0,0) = some P784L10590S0O0.box := by decide +kernel
theorem sourceP784L10590S2O0 : source (784,10590,2,0) = some P784L10590S2O0.box := by decide +kernel
theorem sourceP784L10590S5O0 : source (784,10590,5,0) = some P784L10590S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,10242,1,0) ∨ k = (784,10264,0,0) ∨ k = (784,10264,2,0) ∨ k = (784,10295,4,0) ∨ k = (784,10295,5,0) ∨ k = (784,10358,0,0) ∨ k = (784,10549,1,0) ∨ k = (784,10551,0,0) ∨ k = (784,10551,1,0) ∨ k = (784,10551,3,0) ∨ k = (784,10551,4,0) ∨ k = (784,10589,0,0) ∨ k = (784,10589,1,0) ∨ k = (784,10590,0,0) ∨ k = (784,10590,2,0) ∨ k = (784,10590,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L10242S1O0.box = b := Option.some.inj (sourceP784L10242S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10242S1O0 p w inside
  · subst k
    have same : P784L10264S0O0.box = b := Option.some.inj (sourceP784L10264S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10264S0O0 p w inside
  · subst k
    have same : P784L10264S2O0.box = b := Option.some.inj (sourceP784L10264S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10264S2O0 p w inside
  · subst k
    have same : P784L10295S4O0.box = b := Option.some.inj (sourceP784L10295S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10295S4O0 p w inside
  · subst k
    have same : P784L10295S5O0.box = b := Option.some.inj (sourceP784L10295S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10295S5O0 p w inside
  · subst k
    have same : P784L10358S0O0.box = b := Option.some.inj (sourceP784L10358S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10358S0O0 p w inside
  · subst k
    have same : P784L10549S1O0.box = b := Option.some.inj (sourceP784L10549S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10549S1O0 p w inside
  · subst k
    have same : P784L10551S0O0.box = b := Option.some.inj (sourceP784L10551S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10551S0O0 p w inside
  · subst k
    have same : P784L10551S1O0.box = b := Option.some.inj (sourceP784L10551S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10551S1O0 p w inside
  · subst k
    have same : P784L10551S3O0.box = b := Option.some.inj (sourceP784L10551S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10551S3O0 p w inside
  · subst k
    have same : P784L10551S4O0.box = b := Option.some.inj (sourceP784L10551S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10551S4O0 p w inside
  · subst k
    have same : P784L10589S0O0.box = b := Option.some.inj (sourceP784L10589S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10589S0O0 p w inside
  · subst k
    have same : P784L10589S1O0.box = b := Option.some.inj (sourceP784L10589S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10589S1O0 p w inside
  · subst k
    have same : P784L10590S0O0.box = b := Option.some.inj (sourceP784L10590S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10590S0O0 p w inside
  · subst k
    have same : P784L10590S2O0.box = b := Option.some.inj (sourceP784L10590S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10590S2O0 p w inside
  · subst k
    have same : P784L10590S5O0.box = b := Option.some.inj (sourceP784L10590S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0012.rowP784L10590S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0012
