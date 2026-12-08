import Cloud.Route.Crop.AppliedLinksPart0225Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0225Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((225,35,0,0),P225L35S0O0.box),((225,35,1,0),P225L35S1O0.box),((225,175,0,0),P225L175S0O0.box),((225,175,1,0),P225L175S1O0.box),((225,175,2,0),P225L175S2O0.box),((225,178,0,0),P225L178S0O0.box),((225,178,1,0),P225L178S1O0.box),((225,178,2,0),P225L178S2O0.box),((225,178,3,0),P225L178S3O0.box),((225,186,0,0),P225L186S0O0.box),((225,209,2,0),P225L209S2O0.box),((225,209,4,0),P225L209S4O0.box),((225,223,0,0),P225L223S0O0.box),((225,223,1,0),P225L223S1O0.box),((225,226,0,0),P225L226S0O0.box),((225,226,1,0),P225L226S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP225L35S0O0 : source (225,35,0,0) = some P225L35S0O0.box := by decide +kernel
theorem sourceP225L35S1O0 : source (225,35,1,0) = some P225L35S1O0.box := by decide +kernel
theorem sourceP225L175S0O0 : source (225,175,0,0) = some P225L175S0O0.box := by decide +kernel
theorem sourceP225L175S1O0 : source (225,175,1,0) = some P225L175S1O0.box := by decide +kernel
theorem sourceP225L175S2O0 : source (225,175,2,0) = some P225L175S2O0.box := by decide +kernel
theorem sourceP225L178S0O0 : source (225,178,0,0) = some P225L178S0O0.box := by decide +kernel
theorem sourceP225L178S1O0 : source (225,178,1,0) = some P225L178S1O0.box := by decide +kernel
theorem sourceP225L178S2O0 : source (225,178,2,0) = some P225L178S2O0.box := by decide +kernel
theorem sourceP225L178S3O0 : source (225,178,3,0) = some P225L178S3O0.box := by decide +kernel
theorem sourceP225L186S0O0 : source (225,186,0,0) = some P225L186S0O0.box := by decide +kernel
theorem sourceP225L209S2O0 : source (225,209,2,0) = some P225L209S2O0.box := by decide +kernel
theorem sourceP225L209S4O0 : source (225,209,4,0) = some P225L209S4O0.box := by decide +kernel
theorem sourceP225L223S0O0 : source (225,223,0,0) = some P225L223S0O0.box := by decide +kernel
theorem sourceP225L223S1O0 : source (225,223,1,0) = some P225L223S1O0.box := by decide +kernel
theorem sourceP225L226S0O0 : source (225,226,0,0) = some P225L226S0O0.box := by decide +kernel
theorem sourceP225L226S1O0 : source (225,226,1,0) = some P225L226S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (225,35,0,0) ∨ k = (225,35,1,0) ∨ k = (225,175,0,0) ∨ k = (225,175,1,0) ∨ k = (225,175,2,0) ∨ k = (225,178,0,0) ∨ k = (225,178,1,0) ∨ k = (225,178,2,0) ∨ k = (225,178,3,0) ∨ k = (225,186,0,0) ∨ k = (225,209,2,0) ∨ k = (225,209,4,0) ∨ k = (225,223,0,0) ∨ k = (225,223,1,0) ∨ k = (225,226,0,0) ∨ k = (225,226,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0225.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P225L35S0O0.box = b := Option.some.inj (sourceP225L35S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L35S0O0 p w inside
  · subst k
    have same : P225L35S1O0.box = b := Option.some.inj (sourceP225L35S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L35S1O0 p w inside
  · subst k
    have same : P225L175S0O0.box = b := Option.some.inj (sourceP225L175S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L175S0O0 p w inside
  · subst k
    have same : P225L175S1O0.box = b := Option.some.inj (sourceP225L175S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L175S1O0 p w inside
  · subst k
    have same : P225L175S2O0.box = b := Option.some.inj (sourceP225L175S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L175S2O0 p w inside
  · subst k
    have same : P225L178S0O0.box = b := Option.some.inj (sourceP225L178S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L178S0O0 p w inside
  · subst k
    have same : P225L178S1O0.box = b := Option.some.inj (sourceP225L178S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L178S1O0 p w inside
  · subst k
    have same : P225L178S2O0.box = b := Option.some.inj (sourceP225L178S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L178S2O0 p w inside
  · subst k
    have same : P225L178S3O0.box = b := Option.some.inj (sourceP225L178S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L178S3O0 p w inside
  · subst k
    have same : P225L186S0O0.box = b := Option.some.inj (sourceP225L186S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L186S0O0 p w inside
  · subst k
    have same : P225L209S2O0.box = b := Option.some.inj (sourceP225L209S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L209S2O0 p w inside
  · subst k
    have same : P225L209S4O0.box = b := Option.some.inj (sourceP225L209S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L209S4O0 p w inside
  · subst k
    have same : P225L223S0O0.box = b := Option.some.inj (sourceP225L223S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L223S0O0 p w inside
  · subst k
    have same : P225L223S1O0.box = b := Option.some.inj (sourceP225L223S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L223S1O0 p w inside
  · subst k
    have same : P225L226S0O0.box = b := Option.some.inj (sourceP225L226S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L226S0O0 p w inside
  · subst k
    have same : P225L226S1O0.box = b := Option.some.inj (sourceP225L226S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0000.rowP225L226S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0225Block0000
