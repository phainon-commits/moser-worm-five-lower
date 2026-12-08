import Cloud.Route.Crop.AppliedLinksPart0131Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((131,1449,0,0),P131L1449S0O0.box),((131,1463,0,0),P131L1463S0O0.box),((131,1463,1,0),P131L1463S1O0.box),((131,1481,0,0),P131L1481S0O0.box),((131,1510,0,0),P131L1510S0O0.box),((131,1510,1,0),P131L1510S1O0.box),((131,1535,0,0),P131L1535S0O0.box),((131,1535,1,0),P131L1535S1O0.box),((131,1535,2,0),P131L1535S2O0.box),((131,1535,3,0),P131L1535S3O0.box),((131,1720,0,0),P131L1720S0O0.box),((131,1720,1,0),P131L1720S1O0.box),((131,1720,2,0),P131L1720S2O0.box),((131,1720,3,0),P131L1720S3O0.box),((131,1724,0,0),P131L1724S0O0.box),((131,1724,1,0),P131L1724S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP131L1449S0O0 : source (131,1449,0,0) = some P131L1449S0O0.box := by decide +kernel
theorem sourceP131L1463S0O0 : source (131,1463,0,0) = some P131L1463S0O0.box := by decide +kernel
theorem sourceP131L1463S1O0 : source (131,1463,1,0) = some P131L1463S1O0.box := by decide +kernel
theorem sourceP131L1481S0O0 : source (131,1481,0,0) = some P131L1481S0O0.box := by decide +kernel
theorem sourceP131L1510S0O0 : source (131,1510,0,0) = some P131L1510S0O0.box := by decide +kernel
theorem sourceP131L1510S1O0 : source (131,1510,1,0) = some P131L1510S1O0.box := by decide +kernel
theorem sourceP131L1535S0O0 : source (131,1535,0,0) = some P131L1535S0O0.box := by decide +kernel
theorem sourceP131L1535S1O0 : source (131,1535,1,0) = some P131L1535S1O0.box := by decide +kernel
theorem sourceP131L1535S2O0 : source (131,1535,2,0) = some P131L1535S2O0.box := by decide +kernel
theorem sourceP131L1535S3O0 : source (131,1535,3,0) = some P131L1535S3O0.box := by decide +kernel
theorem sourceP131L1720S0O0 : source (131,1720,0,0) = some P131L1720S0O0.box := by decide +kernel
theorem sourceP131L1720S1O0 : source (131,1720,1,0) = some P131L1720S1O0.box := by decide +kernel
theorem sourceP131L1720S2O0 : source (131,1720,2,0) = some P131L1720S2O0.box := by decide +kernel
theorem sourceP131L1720S3O0 : source (131,1720,3,0) = some P131L1720S3O0.box := by decide +kernel
theorem sourceP131L1724S0O0 : source (131,1724,0,0) = some P131L1724S0O0.box := by decide +kernel
theorem sourceP131L1724S1O0 : source (131,1724,1,0) = some P131L1724S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (131,1449,0,0) ∨ k = (131,1463,0,0) ∨ k = (131,1463,1,0) ∨ k = (131,1481,0,0) ∨ k = (131,1510,0,0) ∨ k = (131,1510,1,0) ∨ k = (131,1535,0,0) ∨ k = (131,1535,1,0) ∨ k = (131,1535,2,0) ∨ k = (131,1535,3,0) ∨ k = (131,1720,0,0) ∨ k = (131,1720,1,0) ∨ k = (131,1720,2,0) ∨ k = (131,1720,3,0) ∨ k = (131,1724,0,0) ∨ k = (131,1724,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0131.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P131L1449S0O0.box = b := Option.some.inj (sourceP131L1449S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1449S0O0 p w inside
  · subst k
    have same : P131L1463S0O0.box = b := Option.some.inj (sourceP131L1463S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1463S0O0 p w inside
  · subst k
    have same : P131L1463S1O0.box = b := Option.some.inj (sourceP131L1463S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1463S1O0 p w inside
  · subst k
    have same : P131L1481S0O0.box = b := Option.some.inj (sourceP131L1481S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1481S0O0 p w inside
  · subst k
    have same : P131L1510S0O0.box = b := Option.some.inj (sourceP131L1510S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1510S0O0 p w inside
  · subst k
    have same : P131L1510S1O0.box = b := Option.some.inj (sourceP131L1510S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1510S1O0 p w inside
  · subst k
    have same : P131L1535S0O0.box = b := Option.some.inj (sourceP131L1535S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1535S0O0 p w inside
  · subst k
    have same : P131L1535S1O0.box = b := Option.some.inj (sourceP131L1535S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1535S1O0 p w inside
  · subst k
    have same : P131L1535S2O0.box = b := Option.some.inj (sourceP131L1535S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1535S2O0 p w inside
  · subst k
    have same : P131L1535S3O0.box = b := Option.some.inj (sourceP131L1535S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1535S3O0 p w inside
  · subst k
    have same : P131L1720S0O0.box = b := Option.some.inj (sourceP131L1720S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1720S0O0 p w inside
  · subst k
    have same : P131L1720S1O0.box = b := Option.some.inj (sourceP131L1720S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1720S1O0 p w inside
  · subst k
    have same : P131L1720S2O0.box = b := Option.some.inj (sourceP131L1720S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1720S2O0 p w inside
  · subst k
    have same : P131L1720S3O0.box = b := Option.some.inj (sourceP131L1720S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1720S3O0 p w inside
  · subst k
    have same : P131L1724S0O0.box = b := Option.some.inj (sourceP131L1724S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1724S0O0 p w inside
  · subst k
    have same : P131L1724S1O0.box = b := Option.some.inj (sourceP131L1724S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0003.rowP131L1724S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0003
