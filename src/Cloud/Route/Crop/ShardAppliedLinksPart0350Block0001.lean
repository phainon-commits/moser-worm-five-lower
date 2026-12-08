import Cloud.Route.Crop.AppliedLinksPart0350Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0350Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((350,671,5,0),P350L671S5O0.box),((350,671,6,0),P350L671S6O0.box),((350,671,7,0),P350L671S7O0.box),((350,671,11,0),P350L671S11O0.box),((350,671,12,0),P350L671S12O0.box),((350,758,3,0),P350L758S3O0.box),((350,761,6,0),P350L761S6O0.box),((350,761,14,0),P350L761S14O0.box),((350,761,17,0),P350L761S17O0.box),((350,761,27,0),P350L761S27O0.box),((350,761,28,0),P350L761S28O0.box),((350,761,31,0),P350L761S31O0.box),((350,761,32,0),P350L761S32O0.box),((350,765,0,0),P350L765S0O0.box),((350,765,1,0),P350L765S1O0.box),((350,789,0,0),P350L789S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP350L671S5O0 : source (350,671,5,0) = some P350L671S5O0.box := by decide +kernel
theorem sourceP350L671S6O0 : source (350,671,6,0) = some P350L671S6O0.box := by decide +kernel
theorem sourceP350L671S7O0 : source (350,671,7,0) = some P350L671S7O0.box := by decide +kernel
theorem sourceP350L671S11O0 : source (350,671,11,0) = some P350L671S11O0.box := by decide +kernel
theorem sourceP350L671S12O0 : source (350,671,12,0) = some P350L671S12O0.box := by decide +kernel
theorem sourceP350L758S3O0 : source (350,758,3,0) = some P350L758S3O0.box := by decide +kernel
theorem sourceP350L761S6O0 : source (350,761,6,0) = some P350L761S6O0.box := by decide +kernel
theorem sourceP350L761S14O0 : source (350,761,14,0) = some P350L761S14O0.box := by decide +kernel
theorem sourceP350L761S17O0 : source (350,761,17,0) = some P350L761S17O0.box := by decide +kernel
theorem sourceP350L761S27O0 : source (350,761,27,0) = some P350L761S27O0.box := by decide +kernel
theorem sourceP350L761S28O0 : source (350,761,28,0) = some P350L761S28O0.box := by decide +kernel
theorem sourceP350L761S31O0 : source (350,761,31,0) = some P350L761S31O0.box := by decide +kernel
theorem sourceP350L761S32O0 : source (350,761,32,0) = some P350L761S32O0.box := by decide +kernel
theorem sourceP350L765S0O0 : source (350,765,0,0) = some P350L765S0O0.box := by decide +kernel
theorem sourceP350L765S1O0 : source (350,765,1,0) = some P350L765S1O0.box := by decide +kernel
theorem sourceP350L789S0O0 : source (350,789,0,0) = some P350L789S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (350,671,5,0) ∨ k = (350,671,6,0) ∨ k = (350,671,7,0) ∨ k = (350,671,11,0) ∨ k = (350,671,12,0) ∨ k = (350,758,3,0) ∨ k = (350,761,6,0) ∨ k = (350,761,14,0) ∨ k = (350,761,17,0) ∨ k = (350,761,27,0) ∨ k = (350,761,28,0) ∨ k = (350,761,31,0) ∨ k = (350,761,32,0) ∨ k = (350,765,0,0) ∨ k = (350,765,1,0) ∨ k = (350,789,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0350.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P350L671S5O0.box = b := Option.some.inj (sourceP350L671S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L671S5O0 p w inside
  · subst k
    have same : P350L671S6O0.box = b := Option.some.inj (sourceP350L671S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L671S6O0 p w inside
  · subst k
    have same : P350L671S7O0.box = b := Option.some.inj (sourceP350L671S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L671S7O0 p w inside
  · subst k
    have same : P350L671S11O0.box = b := Option.some.inj (sourceP350L671S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L671S11O0 p w inside
  · subst k
    have same : P350L671S12O0.box = b := Option.some.inj (sourceP350L671S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L671S12O0 p w inside
  · subst k
    have same : P350L758S3O0.box = b := Option.some.inj (sourceP350L758S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L758S3O0 p w inside
  · subst k
    have same : P350L761S6O0.box = b := Option.some.inj (sourceP350L761S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L761S6O0 p w inside
  · subst k
    have same : P350L761S14O0.box = b := Option.some.inj (sourceP350L761S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L761S14O0 p w inside
  · subst k
    have same : P350L761S17O0.box = b := Option.some.inj (sourceP350L761S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L761S17O0 p w inside
  · subst k
    have same : P350L761S27O0.box = b := Option.some.inj (sourceP350L761S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L761S27O0 p w inside
  · subst k
    have same : P350L761S28O0.box = b := Option.some.inj (sourceP350L761S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L761S28O0 p w inside
  · subst k
    have same : P350L761S31O0.box = b := Option.some.inj (sourceP350L761S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L761S31O0 p w inside
  · subst k
    have same : P350L761S32O0.box = b := Option.some.inj (sourceP350L761S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L761S32O0 p w inside
  · subst k
    have same : P350L765S0O0.box = b := Option.some.inj (sourceP350L765S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L765S0O0 p w inside
  · subst k
    have same : P350L765S1O0.box = b := Option.some.inj (sourceP350L765S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L765S1O0 p w inside
  · subst k
    have same : P350L789S0O0.box = b := Option.some.inj (sourceP350L789S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0001.rowP350L789S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0350Block0001
