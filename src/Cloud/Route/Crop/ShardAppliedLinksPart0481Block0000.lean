import Cloud.Route.Crop.AppliedLinksPart0481Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0481Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((481,257,0,0),P481L257S0O0.box),((481,605,0,0),P481L605S0O0.box),((481,605,1,0),P481L605S1O0.box),((481,605,2,0),P481L605S2O0.box),((481,605,3,0),P481L605S3O0.box),((481,605,5,0),P481L605S5O0.box),((481,605,6,0),P481L605S6O0.box),((481,605,11,0),P481L605S11O0.box),((481,605,13,0),P481L605S13O0.box),((481,605,14,0),P481L605S14O0.box),((481,1128,0,0),P481L1128S0O0.box),((481,1128,1,0),P481L1128S1O0.box),((481,1128,2,0),P481L1128S2O0.box),((481,1128,3,0),P481L1128S3O0.box),((481,1128,4,0),P481L1128S4O0.box),((481,1128,5,0),P481L1128S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP481L257S0O0 : source (481,257,0,0) = some P481L257S0O0.box := by decide +kernel
theorem sourceP481L605S0O0 : source (481,605,0,0) = some P481L605S0O0.box := by decide +kernel
theorem sourceP481L605S1O0 : source (481,605,1,0) = some P481L605S1O0.box := by decide +kernel
theorem sourceP481L605S2O0 : source (481,605,2,0) = some P481L605S2O0.box := by decide +kernel
theorem sourceP481L605S3O0 : source (481,605,3,0) = some P481L605S3O0.box := by decide +kernel
theorem sourceP481L605S5O0 : source (481,605,5,0) = some P481L605S5O0.box := by decide +kernel
theorem sourceP481L605S6O0 : source (481,605,6,0) = some P481L605S6O0.box := by decide +kernel
theorem sourceP481L605S11O0 : source (481,605,11,0) = some P481L605S11O0.box := by decide +kernel
theorem sourceP481L605S13O0 : source (481,605,13,0) = some P481L605S13O0.box := by decide +kernel
theorem sourceP481L605S14O0 : source (481,605,14,0) = some P481L605S14O0.box := by decide +kernel
theorem sourceP481L1128S0O0 : source (481,1128,0,0) = some P481L1128S0O0.box := by decide +kernel
theorem sourceP481L1128S1O0 : source (481,1128,1,0) = some P481L1128S1O0.box := by decide +kernel
theorem sourceP481L1128S2O0 : source (481,1128,2,0) = some P481L1128S2O0.box := by decide +kernel
theorem sourceP481L1128S3O0 : source (481,1128,3,0) = some P481L1128S3O0.box := by decide +kernel
theorem sourceP481L1128S4O0 : source (481,1128,4,0) = some P481L1128S4O0.box := by decide +kernel
theorem sourceP481L1128S5O0 : source (481,1128,5,0) = some P481L1128S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (481,257,0,0) ∨ k = (481,605,0,0) ∨ k = (481,605,1,0) ∨ k = (481,605,2,0) ∨ k = (481,605,3,0) ∨ k = (481,605,5,0) ∨ k = (481,605,6,0) ∨ k = (481,605,11,0) ∨ k = (481,605,13,0) ∨ k = (481,605,14,0) ∨ k = (481,1128,0,0) ∨ k = (481,1128,1,0) ∨ k = (481,1128,2,0) ∨ k = (481,1128,3,0) ∨ k = (481,1128,4,0) ∨ k = (481,1128,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0481.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P481L257S0O0.box = b := Option.some.inj (sourceP481L257S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L257S0O0 p w inside
  · subst k
    have same : P481L605S0O0.box = b := Option.some.inj (sourceP481L605S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L605S0O0 p w inside
  · subst k
    have same : P481L605S1O0.box = b := Option.some.inj (sourceP481L605S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L605S1O0 p w inside
  · subst k
    have same : P481L605S2O0.box = b := Option.some.inj (sourceP481L605S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L605S2O0 p w inside
  · subst k
    have same : P481L605S3O0.box = b := Option.some.inj (sourceP481L605S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L605S3O0 p w inside
  · subst k
    have same : P481L605S5O0.box = b := Option.some.inj (sourceP481L605S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L605S5O0 p w inside
  · subst k
    have same : P481L605S6O0.box = b := Option.some.inj (sourceP481L605S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L605S6O0 p w inside
  · subst k
    have same : P481L605S11O0.box = b := Option.some.inj (sourceP481L605S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L605S11O0 p w inside
  · subst k
    have same : P481L605S13O0.box = b := Option.some.inj (sourceP481L605S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L605S13O0 p w inside
  · subst k
    have same : P481L605S14O0.box = b := Option.some.inj (sourceP481L605S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L605S14O0 p w inside
  · subst k
    have same : P481L1128S0O0.box = b := Option.some.inj (sourceP481L1128S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L1128S0O0 p w inside
  · subst k
    have same : P481L1128S1O0.box = b := Option.some.inj (sourceP481L1128S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L1128S1O0 p w inside
  · subst k
    have same : P481L1128S2O0.box = b := Option.some.inj (sourceP481L1128S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L1128S2O0 p w inside
  · subst k
    have same : P481L1128S3O0.box = b := Option.some.inj (sourceP481L1128S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L1128S3O0 p w inside
  · subst k
    have same : P481L1128S4O0.box = b := Option.some.inj (sourceP481L1128S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L1128S4O0 p w inside
  · subst k
    have same : P481L1128S5O0.box = b := Option.some.inj (sourceP481L1128S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0481Block0000.rowP481L1128S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0481Block0000
