import Cloud.Route.Crop.AppliedLinksPart0000Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,6853,1,0),P0L6853S1O0.box),((0,6853,3,0),P0L6853S3O0.box),((0,6853,5,0),P0L6853S5O0.box),((0,6853,9,0),P0L6853S9O0.box),((0,6853,11,0),P0L6853S11O0.box),((0,6853,13,0),P0L6853S13O0.box),((0,6853,15,0),P0L6853S15O0.box),((0,6853,16,0),P0L6853S16O0.box),((0,6853,17,0),P0L6853S17O0.box),((0,6853,18,0),P0L6853S18O0.box),((0,6853,21,0),P0L6853S21O0.box),((0,6853,24,0),P0L6853S24O0.box),((0,6859,0,0),P0L6859S0O0.box),((0,6867,0,0),P0L6867S0O0.box),((0,6874,0,0),P0L6874S0O0.box),((0,6874,1,0),P0L6874S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L6853S1O0 : source (0,6853,1,0) = some P0L6853S1O0.box := by decide +kernel
theorem sourceP0L6853S3O0 : source (0,6853,3,0) = some P0L6853S3O0.box := by decide +kernel
theorem sourceP0L6853S5O0 : source (0,6853,5,0) = some P0L6853S5O0.box := by decide +kernel
theorem sourceP0L6853S9O0 : source (0,6853,9,0) = some P0L6853S9O0.box := by decide +kernel
theorem sourceP0L6853S11O0 : source (0,6853,11,0) = some P0L6853S11O0.box := by decide +kernel
theorem sourceP0L6853S13O0 : source (0,6853,13,0) = some P0L6853S13O0.box := by decide +kernel
theorem sourceP0L6853S15O0 : source (0,6853,15,0) = some P0L6853S15O0.box := by decide +kernel
theorem sourceP0L6853S16O0 : source (0,6853,16,0) = some P0L6853S16O0.box := by decide +kernel
theorem sourceP0L6853S17O0 : source (0,6853,17,0) = some P0L6853S17O0.box := by decide +kernel
theorem sourceP0L6853S18O0 : source (0,6853,18,0) = some P0L6853S18O0.box := by decide +kernel
theorem sourceP0L6853S21O0 : source (0,6853,21,0) = some P0L6853S21O0.box := by decide +kernel
theorem sourceP0L6853S24O0 : source (0,6853,24,0) = some P0L6853S24O0.box := by decide +kernel
theorem sourceP0L6859S0O0 : source (0,6859,0,0) = some P0L6859S0O0.box := by decide +kernel
theorem sourceP0L6867S0O0 : source (0,6867,0,0) = some P0L6867S0O0.box := by decide +kernel
theorem sourceP0L6874S0O0 : source (0,6874,0,0) = some P0L6874S0O0.box := by decide +kernel
theorem sourceP0L6874S1O0 : source (0,6874,1,0) = some P0L6874S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,6853,1,0) ∨ k = (0,6853,3,0) ∨ k = (0,6853,5,0) ∨ k = (0,6853,9,0) ∨ k = (0,6853,11,0) ∨ k = (0,6853,13,0) ∨ k = (0,6853,15,0) ∨ k = (0,6853,16,0) ∨ k = (0,6853,17,0) ∨ k = (0,6853,18,0) ∨ k = (0,6853,21,0) ∨ k = (0,6853,24,0) ∨ k = (0,6859,0,0) ∨ k = (0,6867,0,0) ∨ k = (0,6874,0,0) ∨ k = (0,6874,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L6853S1O0.box = b := Option.some.inj (sourceP0L6853S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S1O0 p w inside
  · subst k
    have same : P0L6853S3O0.box = b := Option.some.inj (sourceP0L6853S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S3O0 p w inside
  · subst k
    have same : P0L6853S5O0.box = b := Option.some.inj (sourceP0L6853S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S5O0 p w inside
  · subst k
    have same : P0L6853S9O0.box = b := Option.some.inj (sourceP0L6853S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S9O0 p w inside
  · subst k
    have same : P0L6853S11O0.box = b := Option.some.inj (sourceP0L6853S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S11O0 p w inside
  · subst k
    have same : P0L6853S13O0.box = b := Option.some.inj (sourceP0L6853S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S13O0 p w inside
  · subst k
    have same : P0L6853S15O0.box = b := Option.some.inj (sourceP0L6853S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S15O0 p w inside
  · subst k
    have same : P0L6853S16O0.box = b := Option.some.inj (sourceP0L6853S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S16O0 p w inside
  · subst k
    have same : P0L6853S17O0.box = b := Option.some.inj (sourceP0L6853S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S17O0 p w inside
  · subst k
    have same : P0L6853S18O0.box = b := Option.some.inj (sourceP0L6853S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S18O0 p w inside
  · subst k
    have same : P0L6853S21O0.box = b := Option.some.inj (sourceP0L6853S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S21O0 p w inside
  · subst k
    have same : P0L6853S24O0.box = b := Option.some.inj (sourceP0L6853S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6853S24O0 p w inside
  · subst k
    have same : P0L6859S0O0.box = b := Option.some.inj (sourceP0L6859S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6859S0O0 p w inside
  · subst k
    have same : P0L6867S0O0.box = b := Option.some.inj (sourceP0L6867S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6867S0O0 p w inside
  · subst k
    have same : P0L6874S0O0.box = b := Option.some.inj (sourceP0L6874S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6874S0O0 p w inside
  · subst k
    have same : P0L6874S1O0.box = b := Option.some.inj (sourceP0L6874S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0010.rowP0L6874S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0010
