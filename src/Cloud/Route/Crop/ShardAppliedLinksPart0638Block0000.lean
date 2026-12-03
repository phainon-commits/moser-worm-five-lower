import Cloud.Route.Crop.AppliedLinksPart0638Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((638,25,0,0),P638L25S0O0.box),((638,1041,3,0),P638L1041S3O0.box),((638,1041,4,0),P638L1041S4O0.box),((638,1041,5,0),P638L1041S5O0.box),((638,1041,6,0),P638L1041S6O0.box),((638,1041,7,0),P638L1041S7O0.box),((638,1041,8,0),P638L1041S8O0.box),((638,1041,9,0),P638L1041S9O0.box),((638,1041,10,0),P638L1041S10O0.box),((638,1041,11,0),P638L1041S11O0.box),((638,1041,13,0),P638L1041S13O0.box),((638,1041,15,0),P638L1041S15O0.box),((638,1186,0,0),P638L1186S0O0.box),((638,1186,2,0),P638L1186S2O0.box),((638,1186,3,0),P638L1186S3O0.box),((638,1186,4,0),P638L1186S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP638L25S0O0 : source (638,25,0,0) = some P638L25S0O0.box := by decide +kernel
theorem sourceP638L1041S3O0 : source (638,1041,3,0) = some P638L1041S3O0.box := by decide +kernel
theorem sourceP638L1041S4O0 : source (638,1041,4,0) = some P638L1041S4O0.box := by decide +kernel
theorem sourceP638L1041S5O0 : source (638,1041,5,0) = some P638L1041S5O0.box := by decide +kernel
theorem sourceP638L1041S6O0 : source (638,1041,6,0) = some P638L1041S6O0.box := by decide +kernel
theorem sourceP638L1041S7O0 : source (638,1041,7,0) = some P638L1041S7O0.box := by decide +kernel
theorem sourceP638L1041S8O0 : source (638,1041,8,0) = some P638L1041S8O0.box := by decide +kernel
theorem sourceP638L1041S9O0 : source (638,1041,9,0) = some P638L1041S9O0.box := by decide +kernel
theorem sourceP638L1041S10O0 : source (638,1041,10,0) = some P638L1041S10O0.box := by decide +kernel
theorem sourceP638L1041S11O0 : source (638,1041,11,0) = some P638L1041S11O0.box := by decide +kernel
theorem sourceP638L1041S13O0 : source (638,1041,13,0) = some P638L1041S13O0.box := by decide +kernel
theorem sourceP638L1041S15O0 : source (638,1041,15,0) = some P638L1041S15O0.box := by decide +kernel
theorem sourceP638L1186S0O0 : source (638,1186,0,0) = some P638L1186S0O0.box := by decide +kernel
theorem sourceP638L1186S2O0 : source (638,1186,2,0) = some P638L1186S2O0.box := by decide +kernel
theorem sourceP638L1186S3O0 : source (638,1186,3,0) = some P638L1186S3O0.box := by decide +kernel
theorem sourceP638L1186S4O0 : source (638,1186,4,0) = some P638L1186S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (638,25,0,0) ∨ k = (638,1041,3,0) ∨ k = (638,1041,4,0) ∨ k = (638,1041,5,0) ∨ k = (638,1041,6,0) ∨ k = (638,1041,7,0) ∨ k = (638,1041,8,0) ∨ k = (638,1041,9,0) ∨ k = (638,1041,10,0) ∨ k = (638,1041,11,0) ∨ k = (638,1041,13,0) ∨ k = (638,1041,15,0) ∨ k = (638,1186,0,0) ∨ k = (638,1186,2,0) ∨ k = (638,1186,3,0) ∨ k = (638,1186,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0638.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P638L25S0O0.box = b := Option.some.inj (sourceP638L25S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L25S0O0 p w inside
  · subst k
    have same : P638L1041S3O0.box = b := Option.some.inj (sourceP638L1041S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S3O0 p w inside
  · subst k
    have same : P638L1041S4O0.box = b := Option.some.inj (sourceP638L1041S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S4O0 p w inside
  · subst k
    have same : P638L1041S5O0.box = b := Option.some.inj (sourceP638L1041S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S5O0 p w inside
  · subst k
    have same : P638L1041S6O0.box = b := Option.some.inj (sourceP638L1041S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S6O0 p w inside
  · subst k
    have same : P638L1041S7O0.box = b := Option.some.inj (sourceP638L1041S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S7O0 p w inside
  · subst k
    have same : P638L1041S8O0.box = b := Option.some.inj (sourceP638L1041S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S8O0 p w inside
  · subst k
    have same : P638L1041S9O0.box = b := Option.some.inj (sourceP638L1041S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S9O0 p w inside
  · subst k
    have same : P638L1041S10O0.box = b := Option.some.inj (sourceP638L1041S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S10O0 p w inside
  · subst k
    have same : P638L1041S11O0.box = b := Option.some.inj (sourceP638L1041S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S11O0 p w inside
  · subst k
    have same : P638L1041S13O0.box = b := Option.some.inj (sourceP638L1041S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S13O0 p w inside
  · subst k
    have same : P638L1041S15O0.box = b := Option.some.inj (sourceP638L1041S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1041S15O0 p w inside
  · subst k
    have same : P638L1186S0O0.box = b := Option.some.inj (sourceP638L1186S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1186S0O0 p w inside
  · subst k
    have same : P638L1186S2O0.box = b := Option.some.inj (sourceP638L1186S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1186S2O0 p w inside
  · subst k
    have same : P638L1186S3O0.box = b := Option.some.inj (sourceP638L1186S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1186S3O0 p w inside
  · subst k
    have same : P638L1186S4O0.box = b := Option.some.inj (sourceP638L1186S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0000.rowP638L1186S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0000
