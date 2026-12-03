import Cloud.Route.Crop.AppliedLinksPart0768Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,4088,0,0),P768L4088S0O0.box),((768,4088,1,0),P768L4088S1O0.box),((768,4088,2,0),P768L4088S2O0.box),((768,4088,3,0),P768L4088S3O0.box),((768,4088,4,0),P768L4088S4O0.box),((768,4423,0,0),P768L4423S0O0.box),((768,4501,0,0),P768L4501S0O0.box),((768,4501,1,0),P768L4501S1O0.box),((768,4503,4,0),P768L4503S4O0.box),((768,4503,5,0),P768L4503S5O0.box),((768,4581,0,0),P768L4581S0O0.box),((768,4581,2,0),P768L4581S2O0.box),((768,4581,6,0),P768L4581S6O0.box),((768,4581,7,0),P768L4581S7O0.box),((768,4581,8,0),P768L4581S8O0.box),((768,4583,5,0),P768L4583S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L4088S0O0 : source (768,4088,0,0) = some P768L4088S0O0.box := by decide +kernel
theorem sourceP768L4088S1O0 : source (768,4088,1,0) = some P768L4088S1O0.box := by decide +kernel
theorem sourceP768L4088S2O0 : source (768,4088,2,0) = some P768L4088S2O0.box := by decide +kernel
theorem sourceP768L4088S3O0 : source (768,4088,3,0) = some P768L4088S3O0.box := by decide +kernel
theorem sourceP768L4088S4O0 : source (768,4088,4,0) = some P768L4088S4O0.box := by decide +kernel
theorem sourceP768L4423S0O0 : source (768,4423,0,0) = some P768L4423S0O0.box := by decide +kernel
theorem sourceP768L4501S0O0 : source (768,4501,0,0) = some P768L4501S0O0.box := by decide +kernel
theorem sourceP768L4501S1O0 : source (768,4501,1,0) = some P768L4501S1O0.box := by decide +kernel
theorem sourceP768L4503S4O0 : source (768,4503,4,0) = some P768L4503S4O0.box := by decide +kernel
theorem sourceP768L4503S5O0 : source (768,4503,5,0) = some P768L4503S5O0.box := by decide +kernel
theorem sourceP768L4581S0O0 : source (768,4581,0,0) = some P768L4581S0O0.box := by decide +kernel
theorem sourceP768L4581S2O0 : source (768,4581,2,0) = some P768L4581S2O0.box := by decide +kernel
theorem sourceP768L4581S6O0 : source (768,4581,6,0) = some P768L4581S6O0.box := by decide +kernel
theorem sourceP768L4581S7O0 : source (768,4581,7,0) = some P768L4581S7O0.box := by decide +kernel
theorem sourceP768L4581S8O0 : source (768,4581,8,0) = some P768L4581S8O0.box := by decide +kernel
theorem sourceP768L4583S5O0 : source (768,4583,5,0) = some P768L4583S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,4088,0,0) ∨ k = (768,4088,1,0) ∨ k = (768,4088,2,0) ∨ k = (768,4088,3,0) ∨ k = (768,4088,4,0) ∨ k = (768,4423,0,0) ∨ k = (768,4501,0,0) ∨ k = (768,4501,1,0) ∨ k = (768,4503,4,0) ∨ k = (768,4503,5,0) ∨ k = (768,4581,0,0) ∨ k = (768,4581,2,0) ∨ k = (768,4581,6,0) ∨ k = (768,4581,7,0) ∨ k = (768,4581,8,0) ∨ k = (768,4583,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L4088S0O0.box = b := Option.some.inj (sourceP768L4088S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4088S0O0 p w inside
  · subst k
    have same : P768L4088S1O0.box = b := Option.some.inj (sourceP768L4088S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4088S1O0 p w inside
  · subst k
    have same : P768L4088S2O0.box = b := Option.some.inj (sourceP768L4088S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4088S2O0 p w inside
  · subst k
    have same : P768L4088S3O0.box = b := Option.some.inj (sourceP768L4088S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4088S3O0 p w inside
  · subst k
    have same : P768L4088S4O0.box = b := Option.some.inj (sourceP768L4088S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4088S4O0 p w inside
  · subst k
    have same : P768L4423S0O0.box = b := Option.some.inj (sourceP768L4423S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4423S0O0 p w inside
  · subst k
    have same : P768L4501S0O0.box = b := Option.some.inj (sourceP768L4501S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4501S0O0 p w inside
  · subst k
    have same : P768L4501S1O0.box = b := Option.some.inj (sourceP768L4501S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4501S1O0 p w inside
  · subst k
    have same : P768L4503S4O0.box = b := Option.some.inj (sourceP768L4503S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4503S4O0 p w inside
  · subst k
    have same : P768L4503S5O0.box = b := Option.some.inj (sourceP768L4503S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4503S5O0 p w inside
  · subst k
    have same : P768L4581S0O0.box = b := Option.some.inj (sourceP768L4581S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4581S0O0 p w inside
  · subst k
    have same : P768L4581S2O0.box = b := Option.some.inj (sourceP768L4581S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4581S2O0 p w inside
  · subst k
    have same : P768L4581S6O0.box = b := Option.some.inj (sourceP768L4581S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4581S6O0 p w inside
  · subst k
    have same : P768L4581S7O0.box = b := Option.some.inj (sourceP768L4581S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4581S7O0 p w inside
  · subst k
    have same : P768L4581S8O0.box = b := Option.some.inj (sourceP768L4581S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4581S8O0 p w inside
  · subst k
    have same : P768L4583S5O0.box = b := Option.some.inj (sourceP768L4583S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0007.rowP768L4583S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0007
