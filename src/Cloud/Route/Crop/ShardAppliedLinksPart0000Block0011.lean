import Cloud.Route.Crop.AppliedLinksPart0000Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,6874,3,0),P0L6874S3O0.box),((0,6879,0,0),P0L6879S0O0.box),((0,6879,2,0),P0L6879S2O0.box),((0,6879,5,0),P0L6879S5O0.box),((0,6966,0,0),P0L6966S0O0.box),((0,6966,1,0),P0L6966S1O0.box),((0,6975,0,0),P0L6975S0O0.box),((0,6975,1,0),P0L6975S1O0.box),((0,6975,2,0),P0L6975S2O0.box),((0,7015,2,0),P0L7015S2O0.box),((0,7076,0,0),P0L7076S0O0.box),((0,7076,1,0),P0L7076S1O0.box),((0,7139,0,0),P0L7139S0O0.box),((0,7139,1,0),P0L7139S1O0.box),((0,7139,2,0),P0L7139S2O0.box),((0,7471,0,0),P0L7471S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L6874S3O0 : source (0,6874,3,0) = some P0L6874S3O0.box := by decide +kernel
theorem sourceP0L6879S0O0 : source (0,6879,0,0) = some P0L6879S0O0.box := by decide +kernel
theorem sourceP0L6879S2O0 : source (0,6879,2,0) = some P0L6879S2O0.box := by decide +kernel
theorem sourceP0L6879S5O0 : source (0,6879,5,0) = some P0L6879S5O0.box := by decide +kernel
theorem sourceP0L6966S0O0 : source (0,6966,0,0) = some P0L6966S0O0.box := by decide +kernel
theorem sourceP0L6966S1O0 : source (0,6966,1,0) = some P0L6966S1O0.box := by decide +kernel
theorem sourceP0L6975S0O0 : source (0,6975,0,0) = some P0L6975S0O0.box := by decide +kernel
theorem sourceP0L6975S1O0 : source (0,6975,1,0) = some P0L6975S1O0.box := by decide +kernel
theorem sourceP0L6975S2O0 : source (0,6975,2,0) = some P0L6975S2O0.box := by decide +kernel
theorem sourceP0L7015S2O0 : source (0,7015,2,0) = some P0L7015S2O0.box := by decide +kernel
theorem sourceP0L7076S0O0 : source (0,7076,0,0) = some P0L7076S0O0.box := by decide +kernel
theorem sourceP0L7076S1O0 : source (0,7076,1,0) = some P0L7076S1O0.box := by decide +kernel
theorem sourceP0L7139S0O0 : source (0,7139,0,0) = some P0L7139S0O0.box := by decide +kernel
theorem sourceP0L7139S1O0 : source (0,7139,1,0) = some P0L7139S1O0.box := by decide +kernel
theorem sourceP0L7139S2O0 : source (0,7139,2,0) = some P0L7139S2O0.box := by decide +kernel
theorem sourceP0L7471S0O0 : source (0,7471,0,0) = some P0L7471S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,6874,3,0) ∨ k = (0,6879,0,0) ∨ k = (0,6879,2,0) ∨ k = (0,6879,5,0) ∨ k = (0,6966,0,0) ∨ k = (0,6966,1,0) ∨ k = (0,6975,0,0) ∨ k = (0,6975,1,0) ∨ k = (0,6975,2,0) ∨ k = (0,7015,2,0) ∨ k = (0,7076,0,0) ∨ k = (0,7076,1,0) ∨ k = (0,7139,0,0) ∨ k = (0,7139,1,0) ∨ k = (0,7139,2,0) ∨ k = (0,7471,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L6874S3O0.box = b := Option.some.inj (sourceP0L6874S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L6874S3O0 p w inside
  · subst k
    have same : P0L6879S0O0.box = b := Option.some.inj (sourceP0L6879S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L6879S0O0 p w inside
  · subst k
    have same : P0L6879S2O0.box = b := Option.some.inj (sourceP0L6879S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L6879S2O0 p w inside
  · subst k
    have same : P0L6879S5O0.box = b := Option.some.inj (sourceP0L6879S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L6879S5O0 p w inside
  · subst k
    have same : P0L6966S0O0.box = b := Option.some.inj (sourceP0L6966S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L6966S0O0 p w inside
  · subst k
    have same : P0L6966S1O0.box = b := Option.some.inj (sourceP0L6966S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L6966S1O0 p w inside
  · subst k
    have same : P0L6975S0O0.box = b := Option.some.inj (sourceP0L6975S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L6975S0O0 p w inside
  · subst k
    have same : P0L6975S1O0.box = b := Option.some.inj (sourceP0L6975S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L6975S1O0 p w inside
  · subst k
    have same : P0L6975S2O0.box = b := Option.some.inj (sourceP0L6975S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L6975S2O0 p w inside
  · subst k
    have same : P0L7015S2O0.box = b := Option.some.inj (sourceP0L7015S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L7015S2O0 p w inside
  · subst k
    have same : P0L7076S0O0.box = b := Option.some.inj (sourceP0L7076S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L7076S0O0 p w inside
  · subst k
    have same : P0L7076S1O0.box = b := Option.some.inj (sourceP0L7076S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L7076S1O0 p w inside
  · subst k
    have same : P0L7139S0O0.box = b := Option.some.inj (sourceP0L7139S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L7139S0O0 p w inside
  · subst k
    have same : P0L7139S1O0.box = b := Option.some.inj (sourceP0L7139S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L7139S1O0 p w inside
  · subst k
    have same : P0L7139S2O0.box = b := Option.some.inj (sourceP0L7139S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L7139S2O0 p w inside
  · subst k
    have same : P0L7471S0O0.box = b := Option.some.inj (sourceP0L7471S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0011.rowP0L7471S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0011
