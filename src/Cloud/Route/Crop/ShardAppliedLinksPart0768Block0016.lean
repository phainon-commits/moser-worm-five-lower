import Cloud.Route.Crop.AppliedLinksPart0768Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,12694,0,0),P768L12694S0O0.box),((768,12694,1,0),P768L12694S1O0.box),((768,12704,0,0),P768L12704S0O0.box),((768,12844,0,0),P768L12844S0O0.box),((768,12909,0,0),P768L12909S0O0.box),((768,12909,1,0),P768L12909S1O0.box),((768,13045,0,0),P768L13045S0O0.box),((768,13045,1,0),P768L13045S1O0.box),((768,13150,4,0),P768L13150S4O0.box),((768,14003,0,0),P768L14003S0O0.box),((768,14469,2,0),P768L14469S2O0.box),((768,14826,0,0),P768L14826S0O0.box),((768,14826,1,0),P768L14826S1O0.box),((768,14826,2,0),P768L14826S2O0.box),((768,14826,3,0),P768L14826S3O0.box),((768,14826,8,0),P768L14826S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L12694S0O0 : source (768,12694,0,0) = some P768L12694S0O0.box := by decide +kernel
theorem sourceP768L12694S1O0 : source (768,12694,1,0) = some P768L12694S1O0.box := by decide +kernel
theorem sourceP768L12704S0O0 : source (768,12704,0,0) = some P768L12704S0O0.box := by decide +kernel
theorem sourceP768L12844S0O0 : source (768,12844,0,0) = some P768L12844S0O0.box := by decide +kernel
theorem sourceP768L12909S0O0 : source (768,12909,0,0) = some P768L12909S0O0.box := by decide +kernel
theorem sourceP768L12909S1O0 : source (768,12909,1,0) = some P768L12909S1O0.box := by decide +kernel
theorem sourceP768L13045S0O0 : source (768,13045,0,0) = some P768L13045S0O0.box := by decide +kernel
theorem sourceP768L13045S1O0 : source (768,13045,1,0) = some P768L13045S1O0.box := by decide +kernel
theorem sourceP768L13150S4O0 : source (768,13150,4,0) = some P768L13150S4O0.box := by decide +kernel
theorem sourceP768L14003S0O0 : source (768,14003,0,0) = some P768L14003S0O0.box := by decide +kernel
theorem sourceP768L14469S2O0 : source (768,14469,2,0) = some P768L14469S2O0.box := by decide +kernel
theorem sourceP768L14826S0O0 : source (768,14826,0,0) = some P768L14826S0O0.box := by decide +kernel
theorem sourceP768L14826S1O0 : source (768,14826,1,0) = some P768L14826S1O0.box := by decide +kernel
theorem sourceP768L14826S2O0 : source (768,14826,2,0) = some P768L14826S2O0.box := by decide +kernel
theorem sourceP768L14826S3O0 : source (768,14826,3,0) = some P768L14826S3O0.box := by decide +kernel
theorem sourceP768L14826S8O0 : source (768,14826,8,0) = some P768L14826S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,12694,0,0) ∨ k = (768,12694,1,0) ∨ k = (768,12704,0,0) ∨ k = (768,12844,0,0) ∨ k = (768,12909,0,0) ∨ k = (768,12909,1,0) ∨ k = (768,13045,0,0) ∨ k = (768,13045,1,0) ∨ k = (768,13150,4,0) ∨ k = (768,14003,0,0) ∨ k = (768,14469,2,0) ∨ k = (768,14826,0,0) ∨ k = (768,14826,1,0) ∨ k = (768,14826,2,0) ∨ k = (768,14826,3,0) ∨ k = (768,14826,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L12694S0O0.box = b := Option.some.inj (sourceP768L12694S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L12694S0O0 p w inside
  · subst k
    have same : P768L12694S1O0.box = b := Option.some.inj (sourceP768L12694S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L12694S1O0 p w inside
  · subst k
    have same : P768L12704S0O0.box = b := Option.some.inj (sourceP768L12704S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L12704S0O0 p w inside
  · subst k
    have same : P768L12844S0O0.box = b := Option.some.inj (sourceP768L12844S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L12844S0O0 p w inside
  · subst k
    have same : P768L12909S0O0.box = b := Option.some.inj (sourceP768L12909S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L12909S0O0 p w inside
  · subst k
    have same : P768L12909S1O0.box = b := Option.some.inj (sourceP768L12909S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L12909S1O0 p w inside
  · subst k
    have same : P768L13045S0O0.box = b := Option.some.inj (sourceP768L13045S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L13045S0O0 p w inside
  · subst k
    have same : P768L13045S1O0.box = b := Option.some.inj (sourceP768L13045S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L13045S1O0 p w inside
  · subst k
    have same : P768L13150S4O0.box = b := Option.some.inj (sourceP768L13150S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L13150S4O0 p w inside
  · subst k
    have same : P768L14003S0O0.box = b := Option.some.inj (sourceP768L14003S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L14003S0O0 p w inside
  · subst k
    have same : P768L14469S2O0.box = b := Option.some.inj (sourceP768L14469S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L14469S2O0 p w inside
  · subst k
    have same : P768L14826S0O0.box = b := Option.some.inj (sourceP768L14826S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L14826S0O0 p w inside
  · subst k
    have same : P768L14826S1O0.box = b := Option.some.inj (sourceP768L14826S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L14826S1O0 p w inside
  · subst k
    have same : P768L14826S2O0.box = b := Option.some.inj (sourceP768L14826S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L14826S2O0 p w inside
  · subst k
    have same : P768L14826S3O0.box = b := Option.some.inj (sourceP768L14826S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L14826S3O0 p w inside
  · subst k
    have same : P768L14826S8O0.box = b := Option.some.inj (sourceP768L14826S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0016.rowP768L14826S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0016
