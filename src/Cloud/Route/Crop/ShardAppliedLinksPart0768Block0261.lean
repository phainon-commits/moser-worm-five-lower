import Cloud.Route.Crop.AppliedLinksPart0768Block0261
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0261
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34783,8,0),P768L34783S8O0.box),((768,34784,1,0),P768L34784S1O0.box),((768,34784,4,0),P768L34784S4O0.box),((768,34784,5,0),P768L34784S5O0.box),((768,34786,2,0),P768L34786S2O0.box),((768,34786,3,0),P768L34786S3O0.box),((768,34786,12,0),P768L34786S12O0.box),((768,34786,13,0),P768L34786S13O0.box),((768,34790,1,0),P768L34790S1O0.box),((768,34802,1,0),P768L34802S1O0.box),((768,34802,2,0),P768L34802S2O0.box),((768,34802,8,0),P768L34802S8O0.box),((768,34802,9,0),P768L34802S9O0.box),((768,34802,16,0),P768L34802S16O0.box),((768,34802,17,0),P768L34802S17O0.box),((768,34803,8,0),P768L34803S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34783S8O0 : source (768,34783,8,0) = some P768L34783S8O0.box := by decide +kernel
theorem sourceP768L34784S1O0 : source (768,34784,1,0) = some P768L34784S1O0.box := by decide +kernel
theorem sourceP768L34784S4O0 : source (768,34784,4,0) = some P768L34784S4O0.box := by decide +kernel
theorem sourceP768L34784S5O0 : source (768,34784,5,0) = some P768L34784S5O0.box := by decide +kernel
theorem sourceP768L34786S2O0 : source (768,34786,2,0) = some P768L34786S2O0.box := by decide +kernel
theorem sourceP768L34786S3O0 : source (768,34786,3,0) = some P768L34786S3O0.box := by decide +kernel
theorem sourceP768L34786S12O0 : source (768,34786,12,0) = some P768L34786S12O0.box := by decide +kernel
theorem sourceP768L34786S13O0 : source (768,34786,13,0) = some P768L34786S13O0.box := by decide +kernel
theorem sourceP768L34790S1O0 : source (768,34790,1,0) = some P768L34790S1O0.box := by decide +kernel
theorem sourceP768L34802S1O0 : source (768,34802,1,0) = some P768L34802S1O0.box := by decide +kernel
theorem sourceP768L34802S2O0 : source (768,34802,2,0) = some P768L34802S2O0.box := by decide +kernel
theorem sourceP768L34802S8O0 : source (768,34802,8,0) = some P768L34802S8O0.box := by decide +kernel
theorem sourceP768L34802S9O0 : source (768,34802,9,0) = some P768L34802S9O0.box := by decide +kernel
theorem sourceP768L34802S16O0 : source (768,34802,16,0) = some P768L34802S16O0.box := by decide +kernel
theorem sourceP768L34802S17O0 : source (768,34802,17,0) = some P768L34802S17O0.box := by decide +kernel
theorem sourceP768L34803S8O0 : source (768,34803,8,0) = some P768L34803S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34783,8,0) ∨ k = (768,34784,1,0) ∨ k = (768,34784,4,0) ∨ k = (768,34784,5,0) ∨ k = (768,34786,2,0) ∨ k = (768,34786,3,0) ∨ k = (768,34786,12,0) ∨ k = (768,34786,13,0) ∨ k = (768,34790,1,0) ∨ k = (768,34802,1,0) ∨ k = (768,34802,2,0) ∨ k = (768,34802,8,0) ∨ k = (768,34802,9,0) ∨ k = (768,34802,16,0) ∨ k = (768,34802,17,0) ∨ k = (768,34803,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34783S8O0.box = b := Option.some.inj (sourceP768L34783S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34783S8O0 p w inside
  · subst k
    have same : P768L34784S1O0.box = b := Option.some.inj (sourceP768L34784S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34784S1O0 p w inside
  · subst k
    have same : P768L34784S4O0.box = b := Option.some.inj (sourceP768L34784S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34784S4O0 p w inside
  · subst k
    have same : P768L34784S5O0.box = b := Option.some.inj (sourceP768L34784S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34784S5O0 p w inside
  · subst k
    have same : P768L34786S2O0.box = b := Option.some.inj (sourceP768L34786S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34786S2O0 p w inside
  · subst k
    have same : P768L34786S3O0.box = b := Option.some.inj (sourceP768L34786S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34786S3O0 p w inside
  · subst k
    have same : P768L34786S12O0.box = b := Option.some.inj (sourceP768L34786S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34786S12O0 p w inside
  · subst k
    have same : P768L34786S13O0.box = b := Option.some.inj (sourceP768L34786S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34786S13O0 p w inside
  · subst k
    have same : P768L34790S1O0.box = b := Option.some.inj (sourceP768L34790S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34790S1O0 p w inside
  · subst k
    have same : P768L34802S1O0.box = b := Option.some.inj (sourceP768L34802S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34802S1O0 p w inside
  · subst k
    have same : P768L34802S2O0.box = b := Option.some.inj (sourceP768L34802S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34802S2O0 p w inside
  · subst k
    have same : P768L34802S8O0.box = b := Option.some.inj (sourceP768L34802S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34802S8O0 p w inside
  · subst k
    have same : P768L34802S9O0.box = b := Option.some.inj (sourceP768L34802S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34802S9O0 p w inside
  · subst k
    have same : P768L34802S16O0.box = b := Option.some.inj (sourceP768L34802S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34802S16O0 p w inside
  · subst k
    have same : P768L34802S17O0.box = b := Option.some.inj (sourceP768L34802S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34802S17O0 p w inside
  · subst k
    have same : P768L34803S8O0.box = b := Option.some.inj (sourceP768L34803S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0261.rowP768L34803S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0261
