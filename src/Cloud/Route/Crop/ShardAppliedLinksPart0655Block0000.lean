import Cloud.Route.Crop.AppliedLinksPart0655Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0655Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((655,1118,0,0),P655L1118S0O0.box),((655,1118,1,0),P655L1118S1O0.box),((655,1118,3,0),P655L1118S3O0.box),((655,1118,4,0),P655L1118S4O0.box),((655,1118,5,0),P655L1118S5O0.box),((655,1581,2,0),P655L1581S2O0.box),((655,1581,3,0),P655L1581S3O0.box),((655,1581,4,0),P655L1581S4O0.box),((655,1581,5,0),P655L1581S5O0.box),((655,1581,6,0),P655L1581S6O0.box),((655,1615,0,0),P655L1615S0O0.box),((655,1615,1,0),P655L1615S1O0.box),((655,1615,2,0),P655L1615S2O0.box),((655,1764,0,0),P655L1764S0O0.box),((655,1872,0,0),P655L1872S0O0.box),((655,1872,1,0),P655L1872S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP655L1118S0O0 : source (655,1118,0,0) = some P655L1118S0O0.box := by decide +kernel
theorem sourceP655L1118S1O0 : source (655,1118,1,0) = some P655L1118S1O0.box := by decide +kernel
theorem sourceP655L1118S3O0 : source (655,1118,3,0) = some P655L1118S3O0.box := by decide +kernel
theorem sourceP655L1118S4O0 : source (655,1118,4,0) = some P655L1118S4O0.box := by decide +kernel
theorem sourceP655L1118S5O0 : source (655,1118,5,0) = some P655L1118S5O0.box := by decide +kernel
theorem sourceP655L1581S2O0 : source (655,1581,2,0) = some P655L1581S2O0.box := by decide +kernel
theorem sourceP655L1581S3O0 : source (655,1581,3,0) = some P655L1581S3O0.box := by decide +kernel
theorem sourceP655L1581S4O0 : source (655,1581,4,0) = some P655L1581S4O0.box := by decide +kernel
theorem sourceP655L1581S5O0 : source (655,1581,5,0) = some P655L1581S5O0.box := by decide +kernel
theorem sourceP655L1581S6O0 : source (655,1581,6,0) = some P655L1581S6O0.box := by decide +kernel
theorem sourceP655L1615S0O0 : source (655,1615,0,0) = some P655L1615S0O0.box := by decide +kernel
theorem sourceP655L1615S1O0 : source (655,1615,1,0) = some P655L1615S1O0.box := by decide +kernel
theorem sourceP655L1615S2O0 : source (655,1615,2,0) = some P655L1615S2O0.box := by decide +kernel
theorem sourceP655L1764S0O0 : source (655,1764,0,0) = some P655L1764S0O0.box := by decide +kernel
theorem sourceP655L1872S0O0 : source (655,1872,0,0) = some P655L1872S0O0.box := by decide +kernel
theorem sourceP655L1872S1O0 : source (655,1872,1,0) = some P655L1872S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (655,1118,0,0) ∨ k = (655,1118,1,0) ∨ k = (655,1118,3,0) ∨ k = (655,1118,4,0) ∨ k = (655,1118,5,0) ∨ k = (655,1581,2,0) ∨ k = (655,1581,3,0) ∨ k = (655,1581,4,0) ∨ k = (655,1581,5,0) ∨ k = (655,1581,6,0) ∨ k = (655,1615,0,0) ∨ k = (655,1615,1,0) ∨ k = (655,1615,2,0) ∨ k = (655,1764,0,0) ∨ k = (655,1872,0,0) ∨ k = (655,1872,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0655.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P655L1118S0O0.box = b := Option.some.inj (sourceP655L1118S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1118S0O0 p w inside
  · subst k
    have same : P655L1118S1O0.box = b := Option.some.inj (sourceP655L1118S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1118S1O0 p w inside
  · subst k
    have same : P655L1118S3O0.box = b := Option.some.inj (sourceP655L1118S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1118S3O0 p w inside
  · subst k
    have same : P655L1118S4O0.box = b := Option.some.inj (sourceP655L1118S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1118S4O0 p w inside
  · subst k
    have same : P655L1118S5O0.box = b := Option.some.inj (sourceP655L1118S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1118S5O0 p w inside
  · subst k
    have same : P655L1581S2O0.box = b := Option.some.inj (sourceP655L1581S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1581S2O0 p w inside
  · subst k
    have same : P655L1581S3O0.box = b := Option.some.inj (sourceP655L1581S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1581S3O0 p w inside
  · subst k
    have same : P655L1581S4O0.box = b := Option.some.inj (sourceP655L1581S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1581S4O0 p w inside
  · subst k
    have same : P655L1581S5O0.box = b := Option.some.inj (sourceP655L1581S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1581S5O0 p w inside
  · subst k
    have same : P655L1581S6O0.box = b := Option.some.inj (sourceP655L1581S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1581S6O0 p w inside
  · subst k
    have same : P655L1615S0O0.box = b := Option.some.inj (sourceP655L1615S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1615S0O0 p w inside
  · subst k
    have same : P655L1615S1O0.box = b := Option.some.inj (sourceP655L1615S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1615S1O0 p w inside
  · subst k
    have same : P655L1615S2O0.box = b := Option.some.inj (sourceP655L1615S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1615S2O0 p w inside
  · subst k
    have same : P655L1764S0O0.box = b := Option.some.inj (sourceP655L1764S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1764S0O0 p w inside
  · subst k
    have same : P655L1872S0O0.box = b := Option.some.inj (sourceP655L1872S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1872S0O0 p w inside
  · subst k
    have same : P655L1872S1O0.box = b := Option.some.inj (sourceP655L1872S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0000.rowP655L1872S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0655Block0000
