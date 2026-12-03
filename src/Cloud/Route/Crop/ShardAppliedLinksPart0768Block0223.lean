import Cloud.Route.Crop.AppliedLinksPart0768Block0223
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0223
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30332,20,0),P768L30332S20O0.box),((768,30332,23,0),P768L30332S23O0.box),((768,30332,24,0),P768L30332S24O0.box),((768,30333,1,0),P768L30333S1O0.box),((768,30337,7,0),P768L30337S7O0.box),((768,30337,20,0),P768L30337S20O0.box),((768,30339,2,0),P768L30339S2O0.box),((768,30339,3,0),P768L30339S3O0.box),((768,30339,4,0),P768L30339S4O0.box),((768,30339,5,0),P768L30339S5O0.box),((768,30345,1,0),P768L30345S1O0.box),((768,30348,2,0),P768L30348S2O0.box),((768,30351,5,0),P768L30351S5O0.box),((768,30351,10,0),P768L30351S10O0.box),((768,30351,11,0),P768L30351S11O0.box),((768,30353,0,0),P768L30353S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30332S20O0 : source (768,30332,20,0) = some P768L30332S20O0.box := by decide +kernel
theorem sourceP768L30332S23O0 : source (768,30332,23,0) = some P768L30332S23O0.box := by decide +kernel
theorem sourceP768L30332S24O0 : source (768,30332,24,0) = some P768L30332S24O0.box := by decide +kernel
theorem sourceP768L30333S1O0 : source (768,30333,1,0) = some P768L30333S1O0.box := by decide +kernel
theorem sourceP768L30337S7O0 : source (768,30337,7,0) = some P768L30337S7O0.box := by decide +kernel
theorem sourceP768L30337S20O0 : source (768,30337,20,0) = some P768L30337S20O0.box := by decide +kernel
theorem sourceP768L30339S2O0 : source (768,30339,2,0) = some P768L30339S2O0.box := by decide +kernel
theorem sourceP768L30339S3O0 : source (768,30339,3,0) = some P768L30339S3O0.box := by decide +kernel
theorem sourceP768L30339S4O0 : source (768,30339,4,0) = some P768L30339S4O0.box := by decide +kernel
theorem sourceP768L30339S5O0 : source (768,30339,5,0) = some P768L30339S5O0.box := by decide +kernel
theorem sourceP768L30345S1O0 : source (768,30345,1,0) = some P768L30345S1O0.box := by decide +kernel
theorem sourceP768L30348S2O0 : source (768,30348,2,0) = some P768L30348S2O0.box := by decide +kernel
theorem sourceP768L30351S5O0 : source (768,30351,5,0) = some P768L30351S5O0.box := by decide +kernel
theorem sourceP768L30351S10O0 : source (768,30351,10,0) = some P768L30351S10O0.box := by decide +kernel
theorem sourceP768L30351S11O0 : source (768,30351,11,0) = some P768L30351S11O0.box := by decide +kernel
theorem sourceP768L30353S0O0 : source (768,30353,0,0) = some P768L30353S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30332,20,0) ∨ k = (768,30332,23,0) ∨ k = (768,30332,24,0) ∨ k = (768,30333,1,0) ∨ k = (768,30337,7,0) ∨ k = (768,30337,20,0) ∨ k = (768,30339,2,0) ∨ k = (768,30339,3,0) ∨ k = (768,30339,4,0) ∨ k = (768,30339,5,0) ∨ k = (768,30345,1,0) ∨ k = (768,30348,2,0) ∨ k = (768,30351,5,0) ∨ k = (768,30351,10,0) ∨ k = (768,30351,11,0) ∨ k = (768,30353,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30332S20O0.box = b := Option.some.inj (sourceP768L30332S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30332S20O0 p w inside
  · subst k
    have same : P768L30332S23O0.box = b := Option.some.inj (sourceP768L30332S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30332S23O0 p w inside
  · subst k
    have same : P768L30332S24O0.box = b := Option.some.inj (sourceP768L30332S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30332S24O0 p w inside
  · subst k
    have same : P768L30333S1O0.box = b := Option.some.inj (sourceP768L30333S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30333S1O0 p w inside
  · subst k
    have same : P768L30337S7O0.box = b := Option.some.inj (sourceP768L30337S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30337S7O0 p w inside
  · subst k
    have same : P768L30337S20O0.box = b := Option.some.inj (sourceP768L30337S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30337S20O0 p w inside
  · subst k
    have same : P768L30339S2O0.box = b := Option.some.inj (sourceP768L30339S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30339S2O0 p w inside
  · subst k
    have same : P768L30339S3O0.box = b := Option.some.inj (sourceP768L30339S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30339S3O0 p w inside
  · subst k
    have same : P768L30339S4O0.box = b := Option.some.inj (sourceP768L30339S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30339S4O0 p w inside
  · subst k
    have same : P768L30339S5O0.box = b := Option.some.inj (sourceP768L30339S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30339S5O0 p w inside
  · subst k
    have same : P768L30345S1O0.box = b := Option.some.inj (sourceP768L30345S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30345S1O0 p w inside
  · subst k
    have same : P768L30348S2O0.box = b := Option.some.inj (sourceP768L30348S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30348S2O0 p w inside
  · subst k
    have same : P768L30351S5O0.box = b := Option.some.inj (sourceP768L30351S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30351S5O0 p w inside
  · subst k
    have same : P768L30351S10O0.box = b := Option.some.inj (sourceP768L30351S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30351S10O0 p w inside
  · subst k
    have same : P768L30351S11O0.box = b := Option.some.inj (sourceP768L30351S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30351S11O0 p w inside
  · subst k
    have same : P768L30353S0O0.box = b := Option.some.inj (sourceP768L30353S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0223.rowP768L30353S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0223
