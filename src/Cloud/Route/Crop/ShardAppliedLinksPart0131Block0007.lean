import Cloud.Route.Crop.AppliedLinksPart0131Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((131,2333,2,0),P131L2333S2O0.box),((131,2333,3,0),P131L2333S3O0.box),((131,2333,4,0),P131L2333S4O0.box),((131,2333,5,0),P131L2333S5O0.box),((131,2333,6,0),P131L2333S6O0.box),((131,2333,7,0),P131L2333S7O0.box),((131,2333,8,0),P131L2333S8O0.box),((131,2333,10,0),P131L2333S10O0.box),((131,2338,0,0),P131L2338S0O0.box),((131,2338,1,0),P131L2338S1O0.box),((131,2338,2,0),P131L2338S2O0.box),((131,2385,0,0),P131L2385S0O0.box),((131,2385,1,0),P131L2385S1O0.box),((131,2385,2,0),P131L2385S2O0.box),((131,2385,3,0),P131L2385S3O0.box),((131,2385,4,0),P131L2385S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP131L2333S2O0 : source (131,2333,2,0) = some P131L2333S2O0.box := by decide +kernel
theorem sourceP131L2333S3O0 : source (131,2333,3,0) = some P131L2333S3O0.box := by decide +kernel
theorem sourceP131L2333S4O0 : source (131,2333,4,0) = some P131L2333S4O0.box := by decide +kernel
theorem sourceP131L2333S5O0 : source (131,2333,5,0) = some P131L2333S5O0.box := by decide +kernel
theorem sourceP131L2333S6O0 : source (131,2333,6,0) = some P131L2333S6O0.box := by decide +kernel
theorem sourceP131L2333S7O0 : source (131,2333,7,0) = some P131L2333S7O0.box := by decide +kernel
theorem sourceP131L2333S8O0 : source (131,2333,8,0) = some P131L2333S8O0.box := by decide +kernel
theorem sourceP131L2333S10O0 : source (131,2333,10,0) = some P131L2333S10O0.box := by decide +kernel
theorem sourceP131L2338S0O0 : source (131,2338,0,0) = some P131L2338S0O0.box := by decide +kernel
theorem sourceP131L2338S1O0 : source (131,2338,1,0) = some P131L2338S1O0.box := by decide +kernel
theorem sourceP131L2338S2O0 : source (131,2338,2,0) = some P131L2338S2O0.box := by decide +kernel
theorem sourceP131L2385S0O0 : source (131,2385,0,0) = some P131L2385S0O0.box := by decide +kernel
theorem sourceP131L2385S1O0 : source (131,2385,1,0) = some P131L2385S1O0.box := by decide +kernel
theorem sourceP131L2385S2O0 : source (131,2385,2,0) = some P131L2385S2O0.box := by decide +kernel
theorem sourceP131L2385S3O0 : source (131,2385,3,0) = some P131L2385S3O0.box := by decide +kernel
theorem sourceP131L2385S4O0 : source (131,2385,4,0) = some P131L2385S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (131,2333,2,0) ∨ k = (131,2333,3,0) ∨ k = (131,2333,4,0) ∨ k = (131,2333,5,0) ∨ k = (131,2333,6,0) ∨ k = (131,2333,7,0) ∨ k = (131,2333,8,0) ∨ k = (131,2333,10,0) ∨ k = (131,2338,0,0) ∨ k = (131,2338,1,0) ∨ k = (131,2338,2,0) ∨ k = (131,2385,0,0) ∨ k = (131,2385,1,0) ∨ k = (131,2385,2,0) ∨ k = (131,2385,3,0) ∨ k = (131,2385,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0131.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P131L2333S2O0.box = b := Option.some.inj (sourceP131L2333S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2333S2O0 p w inside
  · subst k
    have same : P131L2333S3O0.box = b := Option.some.inj (sourceP131L2333S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2333S3O0 p w inside
  · subst k
    have same : P131L2333S4O0.box = b := Option.some.inj (sourceP131L2333S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2333S4O0 p w inside
  · subst k
    have same : P131L2333S5O0.box = b := Option.some.inj (sourceP131L2333S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2333S5O0 p w inside
  · subst k
    have same : P131L2333S6O0.box = b := Option.some.inj (sourceP131L2333S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2333S6O0 p w inside
  · subst k
    have same : P131L2333S7O0.box = b := Option.some.inj (sourceP131L2333S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2333S7O0 p w inside
  · subst k
    have same : P131L2333S8O0.box = b := Option.some.inj (sourceP131L2333S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2333S8O0 p w inside
  · subst k
    have same : P131L2333S10O0.box = b := Option.some.inj (sourceP131L2333S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2333S10O0 p w inside
  · subst k
    have same : P131L2338S0O0.box = b := Option.some.inj (sourceP131L2338S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2338S0O0 p w inside
  · subst k
    have same : P131L2338S1O0.box = b := Option.some.inj (sourceP131L2338S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2338S1O0 p w inside
  · subst k
    have same : P131L2338S2O0.box = b := Option.some.inj (sourceP131L2338S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2338S2O0 p w inside
  · subst k
    have same : P131L2385S0O0.box = b := Option.some.inj (sourceP131L2385S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2385S0O0 p w inside
  · subst k
    have same : P131L2385S1O0.box = b := Option.some.inj (sourceP131L2385S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2385S1O0 p w inside
  · subst k
    have same : P131L2385S2O0.box = b := Option.some.inj (sourceP131L2385S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2385S2O0 p w inside
  · subst k
    have same : P131L2385S3O0.box = b := Option.some.inj (sourceP131L2385S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2385S3O0 p w inside
  · subst k
    have same : P131L2385S4O0.box = b := Option.some.inj (sourceP131L2385S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0007.rowP131L2385S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0007
