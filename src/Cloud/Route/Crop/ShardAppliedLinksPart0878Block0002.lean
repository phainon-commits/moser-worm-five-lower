import Cloud.Route.Crop.AppliedLinksPart0878Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0878Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((878,1267,3,0),P878L1267S3O0.box),((878,1267,4,0),P878L1267S4O0.box),((878,1274,0,0),P878L1274S0O0.box),((878,1274,1,0),P878L1274S1O0.box),((878,1274,2,0),P878L1274S2O0.box),((878,1274,4,0),P878L1274S4O0.box),((878,1274,5,0),P878L1274S5O0.box),((878,1274,6,0),P878L1274S6O0.box),((878,1274,7,0),P878L1274S7O0.box),((878,1274,8,0),P878L1274S8O0.box),((878,1274,9,0),P878L1274S9O0.box),((878,1274,10,0),P878L1274S10O0.box),((878,1274,11,0),P878L1274S11O0.box),((878,1274,12,0),P878L1274S12O0.box),((878,1274,13,0),P878L1274S13O0.box),((878,1274,14,0),P878L1274S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP878L1267S3O0 : source (878,1267,3,0) = some P878L1267S3O0.box := by decide +kernel
theorem sourceP878L1267S4O0 : source (878,1267,4,0) = some P878L1267S4O0.box := by decide +kernel
theorem sourceP878L1274S0O0 : source (878,1274,0,0) = some P878L1274S0O0.box := by decide +kernel
theorem sourceP878L1274S1O0 : source (878,1274,1,0) = some P878L1274S1O0.box := by decide +kernel
theorem sourceP878L1274S2O0 : source (878,1274,2,0) = some P878L1274S2O0.box := by decide +kernel
theorem sourceP878L1274S4O0 : source (878,1274,4,0) = some P878L1274S4O0.box := by decide +kernel
theorem sourceP878L1274S5O0 : source (878,1274,5,0) = some P878L1274S5O0.box := by decide +kernel
theorem sourceP878L1274S6O0 : source (878,1274,6,0) = some P878L1274S6O0.box := by decide +kernel
theorem sourceP878L1274S7O0 : source (878,1274,7,0) = some P878L1274S7O0.box := by decide +kernel
theorem sourceP878L1274S8O0 : source (878,1274,8,0) = some P878L1274S8O0.box := by decide +kernel
theorem sourceP878L1274S9O0 : source (878,1274,9,0) = some P878L1274S9O0.box := by decide +kernel
theorem sourceP878L1274S10O0 : source (878,1274,10,0) = some P878L1274S10O0.box := by decide +kernel
theorem sourceP878L1274S11O0 : source (878,1274,11,0) = some P878L1274S11O0.box := by decide +kernel
theorem sourceP878L1274S12O0 : source (878,1274,12,0) = some P878L1274S12O0.box := by decide +kernel
theorem sourceP878L1274S13O0 : source (878,1274,13,0) = some P878L1274S13O0.box := by decide +kernel
theorem sourceP878L1274S14O0 : source (878,1274,14,0) = some P878L1274S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (878,1267,3,0) ∨ k = (878,1267,4,0) ∨ k = (878,1274,0,0) ∨ k = (878,1274,1,0) ∨ k = (878,1274,2,0) ∨ k = (878,1274,4,0) ∨ k = (878,1274,5,0) ∨ k = (878,1274,6,0) ∨ k = (878,1274,7,0) ∨ k = (878,1274,8,0) ∨ k = (878,1274,9,0) ∨ k = (878,1274,10,0) ∨ k = (878,1274,11,0) ∨ k = (878,1274,12,0) ∨ k = (878,1274,13,0) ∨ k = (878,1274,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0878.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P878L1267S3O0.box = b := Option.some.inj (sourceP878L1267S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1267S3O0 p w inside
  · subst k
    have same : P878L1267S4O0.box = b := Option.some.inj (sourceP878L1267S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1267S4O0 p w inside
  · subst k
    have same : P878L1274S0O0.box = b := Option.some.inj (sourceP878L1274S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S0O0 p w inside
  · subst k
    have same : P878L1274S1O0.box = b := Option.some.inj (sourceP878L1274S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S1O0 p w inside
  · subst k
    have same : P878L1274S2O0.box = b := Option.some.inj (sourceP878L1274S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S2O0 p w inside
  · subst k
    have same : P878L1274S4O0.box = b := Option.some.inj (sourceP878L1274S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S4O0 p w inside
  · subst k
    have same : P878L1274S5O0.box = b := Option.some.inj (sourceP878L1274S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S5O0 p w inside
  · subst k
    have same : P878L1274S6O0.box = b := Option.some.inj (sourceP878L1274S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S6O0 p w inside
  · subst k
    have same : P878L1274S7O0.box = b := Option.some.inj (sourceP878L1274S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S7O0 p w inside
  · subst k
    have same : P878L1274S8O0.box = b := Option.some.inj (sourceP878L1274S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S8O0 p w inside
  · subst k
    have same : P878L1274S9O0.box = b := Option.some.inj (sourceP878L1274S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S9O0 p w inside
  · subst k
    have same : P878L1274S10O0.box = b := Option.some.inj (sourceP878L1274S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S10O0 p w inside
  · subst k
    have same : P878L1274S11O0.box = b := Option.some.inj (sourceP878L1274S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S11O0 p w inside
  · subst k
    have same : P878L1274S12O0.box = b := Option.some.inj (sourceP878L1274S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S12O0 p w inside
  · subst k
    have same : P878L1274S13O0.box = b := Option.some.inj (sourceP878L1274S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S13O0 p w inside
  · subst k
    have same : P878L1274S14O0.box = b := Option.some.inj (sourceP878L1274S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0002.rowP878L1274S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0878Block0002
