import Cloud.Route.Crop.AppliedLinksPart0481Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0481Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((481,1142,0,0),P481L1142S0O0.box),((481,1142,1,0),P481L1142S1O0.box),((481,1142,2,0),P481L1142S2O0.box),((481,1142,3,0),P481L1142S3O0.box),((481,1142,4,0),P481L1142S4O0.box),((481,1142,5,0),P481L1142S5O0.box),((481,1142,6,0),P481L1142S6O0.box),((481,1142,7,0),P481L1142S7O0.box),((481,1142,8,0),P481L1142S8O0.box),((481,1142,9,0),P481L1142S9O0.box),((481,1142,10,0),P481L1142S10O0.box),((481,1142,11,0),P481L1142S11O0.box),((481,1148,0,0),P481L1148S0O0.box),((481,1148,1,0),P481L1148S1O0.box),((481,1148,2,0),P481L1148S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP481L1142S0O0 : source (481,1142,0,0) = some P481L1142S0O0.box := by decide +kernel
theorem sourceP481L1142S1O0 : source (481,1142,1,0) = some P481L1142S1O0.box := by decide +kernel
theorem sourceP481L1142S2O0 : source (481,1142,2,0) = some P481L1142S2O0.box := by decide +kernel
theorem sourceP481L1142S3O0 : source (481,1142,3,0) = some P481L1142S3O0.box := by decide +kernel
theorem sourceP481L1142S4O0 : source (481,1142,4,0) = some P481L1142S4O0.box := by decide +kernel
theorem sourceP481L1142S5O0 : source (481,1142,5,0) = some P481L1142S5O0.box := by decide +kernel
theorem sourceP481L1142S6O0 : source (481,1142,6,0) = some P481L1142S6O0.box := by decide +kernel
theorem sourceP481L1142S7O0 : source (481,1142,7,0) = some P481L1142S7O0.box := by decide +kernel
theorem sourceP481L1142S8O0 : source (481,1142,8,0) = some P481L1142S8O0.box := by decide +kernel
theorem sourceP481L1142S9O0 : source (481,1142,9,0) = some P481L1142S9O0.box := by decide +kernel
theorem sourceP481L1142S10O0 : source (481,1142,10,0) = some P481L1142S10O0.box := by decide +kernel
theorem sourceP481L1142S11O0 : source (481,1142,11,0) = some P481L1142S11O0.box := by decide +kernel
theorem sourceP481L1148S0O0 : source (481,1148,0,0) = some P481L1148S0O0.box := by decide +kernel
theorem sourceP481L1148S1O0 : source (481,1148,1,0) = some P481L1148S1O0.box := by decide +kernel
theorem sourceP481L1148S2O0 : source (481,1148,2,0) = some P481L1148S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (481,1142,0,0) ∨ k = (481,1142,1,0) ∨ k = (481,1142,2,0) ∨ k = (481,1142,3,0) ∨ k = (481,1142,4,0) ∨ k = (481,1142,5,0) ∨ k = (481,1142,6,0) ∨ k = (481,1142,7,0) ∨ k = (481,1142,8,0) ∨ k = (481,1142,9,0) ∨ k = (481,1142,10,0) ∨ k = (481,1142,11,0) ∨ k = (481,1148,0,0) ∨ k = (481,1148,1,0) ∨ k = (481,1148,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0481.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · subst k
    have same : P481L1142S0O0.box = b := Option.some.inj (sourceP481L1142S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S0O0 p w inside
  · subst k
    have same : P481L1142S1O0.box = b := Option.some.inj (sourceP481L1142S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S1O0 p w inside
  · subst k
    have same : P481L1142S2O0.box = b := Option.some.inj (sourceP481L1142S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S2O0 p w inside
  · subst k
    have same : P481L1142S3O0.box = b := Option.some.inj (sourceP481L1142S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S3O0 p w inside
  · subst k
    have same : P481L1142S4O0.box = b := Option.some.inj (sourceP481L1142S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S4O0 p w inside
  · subst k
    have same : P481L1142S5O0.box = b := Option.some.inj (sourceP481L1142S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S5O0 p w inside
  · subst k
    have same : P481L1142S6O0.box = b := Option.some.inj (sourceP481L1142S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S6O0 p w inside
  · subst k
    have same : P481L1142S7O0.box = b := Option.some.inj (sourceP481L1142S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S7O0 p w inside
  · subst k
    have same : P481L1142S8O0.box = b := Option.some.inj (sourceP481L1142S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S8O0 p w inside
  · subst k
    have same : P481L1142S9O0.box = b := Option.some.inj (sourceP481L1142S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S9O0 p w inside
  · subst k
    have same : P481L1142S10O0.box = b := Option.some.inj (sourceP481L1142S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S10O0 p w inside
  · subst k
    have same : P481L1142S11O0.box = b := Option.some.inj (sourceP481L1142S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1142S11O0 p w inside
  · subst k
    have same : P481L1148S0O0.box = b := Option.some.inj (sourceP481L1148S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1148S0O0 p w inside
  · subst k
    have same : P481L1148S1O0.box = b := Option.some.inj (sourceP481L1148S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1148S1O0 p w inside
  · subst k
    have same : P481L1148S2O0.box = b := Option.some.inj (sourceP481L1148S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0001.rowP481L1148S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0481Block0001
