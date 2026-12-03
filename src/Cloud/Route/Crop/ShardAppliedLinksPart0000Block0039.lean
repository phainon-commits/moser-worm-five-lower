import Cloud.Route.Crop.AppliedLinksPart0000Block0039
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11738,2,0),P0L11738S2O0.box),((0,11738,3,0),P0L11738S3O0.box),((0,11738,4,0),P0L11738S4O0.box),((0,11738,5,0),P0L11738S5O0.box),((0,11738,6,0),P0L11738S6O0.box),((0,11738,7,0),P0L11738S7O0.box),((0,11738,8,0),P0L11738S8O0.box),((0,11738,9,0),P0L11738S9O0.box),((0,11738,10,0),P0L11738S10O0.box),((0,11738,11,0),P0L11738S11O0.box),((0,11752,0,0),P0L11752S0O0.box),((0,11807,0,0),P0L11807S0O0.box),((0,11807,1,0),P0L11807S1O0.box),((0,11807,2,0),P0L11807S2O0.box),((0,11807,3,0),P0L11807S3O0.box),((0,11807,4,0),P0L11807S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11738S2O0 : source (0,11738,2,0) = some P0L11738S2O0.box := by decide +kernel
theorem sourceP0L11738S3O0 : source (0,11738,3,0) = some P0L11738S3O0.box := by decide +kernel
theorem sourceP0L11738S4O0 : source (0,11738,4,0) = some P0L11738S4O0.box := by decide +kernel
theorem sourceP0L11738S5O0 : source (0,11738,5,0) = some P0L11738S5O0.box := by decide +kernel
theorem sourceP0L11738S6O0 : source (0,11738,6,0) = some P0L11738S6O0.box := by decide +kernel
theorem sourceP0L11738S7O0 : source (0,11738,7,0) = some P0L11738S7O0.box := by decide +kernel
theorem sourceP0L11738S8O0 : source (0,11738,8,0) = some P0L11738S8O0.box := by decide +kernel
theorem sourceP0L11738S9O0 : source (0,11738,9,0) = some P0L11738S9O0.box := by decide +kernel
theorem sourceP0L11738S10O0 : source (0,11738,10,0) = some P0L11738S10O0.box := by decide +kernel
theorem sourceP0L11738S11O0 : source (0,11738,11,0) = some P0L11738S11O0.box := by decide +kernel
theorem sourceP0L11752S0O0 : source (0,11752,0,0) = some P0L11752S0O0.box := by decide +kernel
theorem sourceP0L11807S0O0 : source (0,11807,0,0) = some P0L11807S0O0.box := by decide +kernel
theorem sourceP0L11807S1O0 : source (0,11807,1,0) = some P0L11807S1O0.box := by decide +kernel
theorem sourceP0L11807S2O0 : source (0,11807,2,0) = some P0L11807S2O0.box := by decide +kernel
theorem sourceP0L11807S3O0 : source (0,11807,3,0) = some P0L11807S3O0.box := by decide +kernel
theorem sourceP0L11807S4O0 : source (0,11807,4,0) = some P0L11807S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11738,2,0) ∨ k = (0,11738,3,0) ∨ k = (0,11738,4,0) ∨ k = (0,11738,5,0) ∨ k = (0,11738,6,0) ∨ k = (0,11738,7,0) ∨ k = (0,11738,8,0) ∨ k = (0,11738,9,0) ∨ k = (0,11738,10,0) ∨ k = (0,11738,11,0) ∨ k = (0,11752,0,0) ∨ k = (0,11807,0,0) ∨ k = (0,11807,1,0) ∨ k = (0,11807,2,0) ∨ k = (0,11807,3,0) ∨ k = (0,11807,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11738S2O0.box = b := Option.some.inj (sourceP0L11738S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11738S2O0 p w inside
  · subst k
    have same : P0L11738S3O0.box = b := Option.some.inj (sourceP0L11738S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11738S3O0 p w inside
  · subst k
    have same : P0L11738S4O0.box = b := Option.some.inj (sourceP0L11738S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11738S4O0 p w inside
  · subst k
    have same : P0L11738S5O0.box = b := Option.some.inj (sourceP0L11738S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11738S5O0 p w inside
  · subst k
    have same : P0L11738S6O0.box = b := Option.some.inj (sourceP0L11738S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11738S6O0 p w inside
  · subst k
    have same : P0L11738S7O0.box = b := Option.some.inj (sourceP0L11738S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11738S7O0 p w inside
  · subst k
    have same : P0L11738S8O0.box = b := Option.some.inj (sourceP0L11738S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11738S8O0 p w inside
  · subst k
    have same : P0L11738S9O0.box = b := Option.some.inj (sourceP0L11738S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11738S9O0 p w inside
  · subst k
    have same : P0L11738S10O0.box = b := Option.some.inj (sourceP0L11738S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11738S10O0 p w inside
  · subst k
    have same : P0L11738S11O0.box = b := Option.some.inj (sourceP0L11738S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11738S11O0 p w inside
  · subst k
    have same : P0L11752S0O0.box = b := Option.some.inj (sourceP0L11752S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11752S0O0 p w inside
  · subst k
    have same : P0L11807S0O0.box = b := Option.some.inj (sourceP0L11807S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11807S0O0 p w inside
  · subst k
    have same : P0L11807S1O0.box = b := Option.some.inj (sourceP0L11807S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11807S1O0 p w inside
  · subst k
    have same : P0L11807S2O0.box = b := Option.some.inj (sourceP0L11807S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11807S2O0 p w inside
  · subst k
    have same : P0L11807S3O0.box = b := Option.some.inj (sourceP0L11807S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11807S3O0 p w inside
  · subst k
    have same : P0L11807S4O0.box = b := Option.some.inj (sourceP0L11807S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0039.rowP0L11807S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0039
