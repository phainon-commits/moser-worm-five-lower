import Cloud.Route.Crop.AppliedLinksPart0241Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((241,229,1,0),P241L229S1O0.box),((241,229,2,0),P241L229S2O0.box),((241,229,3,0),P241L229S3O0.box),((241,229,4,0),P241L229S4O0.box),((241,234,3,0),P241L234S3O0.box),((241,234,4,0),P241L234S4O0.box),((241,244,0,0),P241L244S0O0.box),((241,244,1,0),P241L244S1O0.box),((241,244,2,0),P241L244S2O0.box),((241,244,3,0),P241L244S3O0.box),((241,244,4,0),P241L244S4O0.box),((241,244,5,0),P241L244S5O0.box),((241,244,13,0),P241L244S13O0.box),((241,261,0,0),P241L261S0O0.box),((241,261,1,0),P241L261S1O0.box),((241,261,2,0),P241L261S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP241L229S1O0 : source (241,229,1,0) = some P241L229S1O0.box := by decide +kernel
theorem sourceP241L229S2O0 : source (241,229,2,0) = some P241L229S2O0.box := by decide +kernel
theorem sourceP241L229S3O0 : source (241,229,3,0) = some P241L229S3O0.box := by decide +kernel
theorem sourceP241L229S4O0 : source (241,229,4,0) = some P241L229S4O0.box := by decide +kernel
theorem sourceP241L234S3O0 : source (241,234,3,0) = some P241L234S3O0.box := by decide +kernel
theorem sourceP241L234S4O0 : source (241,234,4,0) = some P241L234S4O0.box := by decide +kernel
theorem sourceP241L244S0O0 : source (241,244,0,0) = some P241L244S0O0.box := by decide +kernel
theorem sourceP241L244S1O0 : source (241,244,1,0) = some P241L244S1O0.box := by decide +kernel
theorem sourceP241L244S2O0 : source (241,244,2,0) = some P241L244S2O0.box := by decide +kernel
theorem sourceP241L244S3O0 : source (241,244,3,0) = some P241L244S3O0.box := by decide +kernel
theorem sourceP241L244S4O0 : source (241,244,4,0) = some P241L244S4O0.box := by decide +kernel
theorem sourceP241L244S5O0 : source (241,244,5,0) = some P241L244S5O0.box := by decide +kernel
theorem sourceP241L244S13O0 : source (241,244,13,0) = some P241L244S13O0.box := by decide +kernel
theorem sourceP241L261S0O0 : source (241,261,0,0) = some P241L261S0O0.box := by decide +kernel
theorem sourceP241L261S1O0 : source (241,261,1,0) = some P241L261S1O0.box := by decide +kernel
theorem sourceP241L261S2O0 : source (241,261,2,0) = some P241L261S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (241,229,1,0) ∨ k = (241,229,2,0) ∨ k = (241,229,3,0) ∨ k = (241,229,4,0) ∨ k = (241,234,3,0) ∨ k = (241,234,4,0) ∨ k = (241,244,0,0) ∨ k = (241,244,1,0) ∨ k = (241,244,2,0) ∨ k = (241,244,3,0) ∨ k = (241,244,4,0) ∨ k = (241,244,5,0) ∨ k = (241,244,13,0) ∨ k = (241,261,0,0) ∨ k = (241,261,1,0) ∨ k = (241,261,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0241.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P241L229S1O0.box = b := Option.some.inj (sourceP241L229S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L229S1O0 p w inside
  · subst k
    have same : P241L229S2O0.box = b := Option.some.inj (sourceP241L229S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L229S2O0 p w inside
  · subst k
    have same : P241L229S3O0.box = b := Option.some.inj (sourceP241L229S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L229S3O0 p w inside
  · subst k
    have same : P241L229S4O0.box = b := Option.some.inj (sourceP241L229S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L229S4O0 p w inside
  · subst k
    have same : P241L234S3O0.box = b := Option.some.inj (sourceP241L234S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L234S3O0 p w inside
  · subst k
    have same : P241L234S4O0.box = b := Option.some.inj (sourceP241L234S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L234S4O0 p w inside
  · subst k
    have same : P241L244S0O0.box = b := Option.some.inj (sourceP241L244S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L244S0O0 p w inside
  · subst k
    have same : P241L244S1O0.box = b := Option.some.inj (sourceP241L244S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L244S1O0 p w inside
  · subst k
    have same : P241L244S2O0.box = b := Option.some.inj (sourceP241L244S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L244S2O0 p w inside
  · subst k
    have same : P241L244S3O0.box = b := Option.some.inj (sourceP241L244S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L244S3O0 p w inside
  · subst k
    have same : P241L244S4O0.box = b := Option.some.inj (sourceP241L244S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L244S4O0 p w inside
  · subst k
    have same : P241L244S5O0.box = b := Option.some.inj (sourceP241L244S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L244S5O0 p w inside
  · subst k
    have same : P241L244S13O0.box = b := Option.some.inj (sourceP241L244S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L244S13O0 p w inside
  · subst k
    have same : P241L261S0O0.box = b := Option.some.inj (sourceP241L261S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L261S0O0 p w inside
  · subst k
    have same : P241L261S1O0.box = b := Option.some.inj (sourceP241L261S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L261S1O0 p w inside
  · subst k
    have same : P241L261S2O0.box = b := Option.some.inj (sourceP241L261S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0003.rowP241L261S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0003
