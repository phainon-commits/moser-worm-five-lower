import Cloud.Route.Crop.AppliedLinksPart0131Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((131,1004,3,0),P131L1004S3O0.box),((131,1008,0,0),P131L1008S0O0.box),((131,1008,1,0),P131L1008S1O0.box),((131,1008,2,0),P131L1008S2O0.box),((131,1008,3,0),P131L1008S3O0.box),((131,1008,4,0),P131L1008S4O0.box),((131,1008,5,0),P131L1008S5O0.box),((131,1023,0,0),P131L1023S0O0.box),((131,1023,1,0),P131L1023S1O0.box),((131,1023,2,0),P131L1023S2O0.box),((131,1023,3,0),P131L1023S3O0.box),((131,1023,4,0),P131L1023S4O0.box),((131,1023,5,0),P131L1023S5O0.box),((131,1255,0,0),P131L1255S0O0.box),((131,1255,1,0),P131L1255S1O0.box),((131,1255,2,0),P131L1255S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP131L1004S3O0 : source (131,1004,3,0) = some P131L1004S3O0.box := by decide +kernel
theorem sourceP131L1008S0O0 : source (131,1008,0,0) = some P131L1008S0O0.box := by decide +kernel
theorem sourceP131L1008S1O0 : source (131,1008,1,0) = some P131L1008S1O0.box := by decide +kernel
theorem sourceP131L1008S2O0 : source (131,1008,2,0) = some P131L1008S2O0.box := by decide +kernel
theorem sourceP131L1008S3O0 : source (131,1008,3,0) = some P131L1008S3O0.box := by decide +kernel
theorem sourceP131L1008S4O0 : source (131,1008,4,0) = some P131L1008S4O0.box := by decide +kernel
theorem sourceP131L1008S5O0 : source (131,1008,5,0) = some P131L1008S5O0.box := by decide +kernel
theorem sourceP131L1023S0O0 : source (131,1023,0,0) = some P131L1023S0O0.box := by decide +kernel
theorem sourceP131L1023S1O0 : source (131,1023,1,0) = some P131L1023S1O0.box := by decide +kernel
theorem sourceP131L1023S2O0 : source (131,1023,2,0) = some P131L1023S2O0.box := by decide +kernel
theorem sourceP131L1023S3O0 : source (131,1023,3,0) = some P131L1023S3O0.box := by decide +kernel
theorem sourceP131L1023S4O0 : source (131,1023,4,0) = some P131L1023S4O0.box := by decide +kernel
theorem sourceP131L1023S5O0 : source (131,1023,5,0) = some P131L1023S5O0.box := by decide +kernel
theorem sourceP131L1255S0O0 : source (131,1255,0,0) = some P131L1255S0O0.box := by decide +kernel
theorem sourceP131L1255S1O0 : source (131,1255,1,0) = some P131L1255S1O0.box := by decide +kernel
theorem sourceP131L1255S2O0 : source (131,1255,2,0) = some P131L1255S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (131,1004,3,0) ∨ k = (131,1008,0,0) ∨ k = (131,1008,1,0) ∨ k = (131,1008,2,0) ∨ k = (131,1008,3,0) ∨ k = (131,1008,4,0) ∨ k = (131,1008,5,0) ∨ k = (131,1023,0,0) ∨ k = (131,1023,1,0) ∨ k = (131,1023,2,0) ∨ k = (131,1023,3,0) ∨ k = (131,1023,4,0) ∨ k = (131,1023,5,0) ∨ k = (131,1255,0,0) ∨ k = (131,1255,1,0) ∨ k = (131,1255,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0131.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P131L1004S3O0.box = b := Option.some.inj (sourceP131L1004S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1004S3O0 p w inside
  · subst k
    have same : P131L1008S0O0.box = b := Option.some.inj (sourceP131L1008S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1008S0O0 p w inside
  · subst k
    have same : P131L1008S1O0.box = b := Option.some.inj (sourceP131L1008S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1008S1O0 p w inside
  · subst k
    have same : P131L1008S2O0.box = b := Option.some.inj (sourceP131L1008S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1008S2O0 p w inside
  · subst k
    have same : P131L1008S3O0.box = b := Option.some.inj (sourceP131L1008S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1008S3O0 p w inside
  · subst k
    have same : P131L1008S4O0.box = b := Option.some.inj (sourceP131L1008S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1008S4O0 p w inside
  · subst k
    have same : P131L1008S5O0.box = b := Option.some.inj (sourceP131L1008S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1008S5O0 p w inside
  · subst k
    have same : P131L1023S0O0.box = b := Option.some.inj (sourceP131L1023S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1023S0O0 p w inside
  · subst k
    have same : P131L1023S1O0.box = b := Option.some.inj (sourceP131L1023S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1023S1O0 p w inside
  · subst k
    have same : P131L1023S2O0.box = b := Option.some.inj (sourceP131L1023S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1023S2O0 p w inside
  · subst k
    have same : P131L1023S3O0.box = b := Option.some.inj (sourceP131L1023S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1023S3O0 p w inside
  · subst k
    have same : P131L1023S4O0.box = b := Option.some.inj (sourceP131L1023S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1023S4O0 p w inside
  · subst k
    have same : P131L1023S5O0.box = b := Option.some.inj (sourceP131L1023S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1023S5O0 p w inside
  · subst k
    have same : P131L1255S0O0.box = b := Option.some.inj (sourceP131L1255S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1255S0O0 p w inside
  · subst k
    have same : P131L1255S1O0.box = b := Option.some.inj (sourceP131L1255S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1255S1O0 p w inside
  · subst k
    have same : P131L1255S2O0.box = b := Option.some.inj (sourceP131L1255S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0002.rowP131L1255S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0002
