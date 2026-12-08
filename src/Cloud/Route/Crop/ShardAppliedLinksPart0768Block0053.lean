import Cloud.Route.Crop.AppliedLinksPart0768Block0053
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0053
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23568,3,0),P768L23568S3O0.box),((768,23568,4,0),P768L23568S4O0.box),((768,23568,5,0),P768L23568S5O0.box),((768,23568,6,0),P768L23568S6O0.box),((768,23568,7,0),P768L23568S7O0.box),((768,23578,0,0),P768L23578S0O0.box),((768,23680,0,0),P768L23680S0O0.box),((768,23680,1,0),P768L23680S1O0.box),((768,23831,3,0),P768L23831S3O0.box),((768,24098,0,0),P768L24098S0O0.box),((768,24098,1,0),P768L24098S1O0.box),((768,24098,6,0),P768L24098S6O0.box),((768,24228,2,0),P768L24228S2O0.box),((768,24377,6,0),P768L24377S6O0.box),((768,24377,7,0),P768L24377S7O0.box),((768,24377,8,0),P768L24377S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23568S3O0 : source (768,23568,3,0) = some P768L23568S3O0.box := by decide +kernel
theorem sourceP768L23568S4O0 : source (768,23568,4,0) = some P768L23568S4O0.box := by decide +kernel
theorem sourceP768L23568S5O0 : source (768,23568,5,0) = some P768L23568S5O0.box := by decide +kernel
theorem sourceP768L23568S6O0 : source (768,23568,6,0) = some P768L23568S6O0.box := by decide +kernel
theorem sourceP768L23568S7O0 : source (768,23568,7,0) = some P768L23568S7O0.box := by decide +kernel
theorem sourceP768L23578S0O0 : source (768,23578,0,0) = some P768L23578S0O0.box := by decide +kernel
theorem sourceP768L23680S0O0 : source (768,23680,0,0) = some P768L23680S0O0.box := by decide +kernel
theorem sourceP768L23680S1O0 : source (768,23680,1,0) = some P768L23680S1O0.box := by decide +kernel
theorem sourceP768L23831S3O0 : source (768,23831,3,0) = some P768L23831S3O0.box := by decide +kernel
theorem sourceP768L24098S0O0 : source (768,24098,0,0) = some P768L24098S0O0.box := by decide +kernel
theorem sourceP768L24098S1O0 : source (768,24098,1,0) = some P768L24098S1O0.box := by decide +kernel
theorem sourceP768L24098S6O0 : source (768,24098,6,0) = some P768L24098S6O0.box := by decide +kernel
theorem sourceP768L24228S2O0 : source (768,24228,2,0) = some P768L24228S2O0.box := by decide +kernel
theorem sourceP768L24377S6O0 : source (768,24377,6,0) = some P768L24377S6O0.box := by decide +kernel
theorem sourceP768L24377S7O0 : source (768,24377,7,0) = some P768L24377S7O0.box := by decide +kernel
theorem sourceP768L24377S8O0 : source (768,24377,8,0) = some P768L24377S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23568,3,0) ∨ k = (768,23568,4,0) ∨ k = (768,23568,5,0) ∨ k = (768,23568,6,0) ∨ k = (768,23568,7,0) ∨ k = (768,23578,0,0) ∨ k = (768,23680,0,0) ∨ k = (768,23680,1,0) ∨ k = (768,23831,3,0) ∨ k = (768,24098,0,0) ∨ k = (768,24098,1,0) ∨ k = (768,24098,6,0) ∨ k = (768,24228,2,0) ∨ k = (768,24377,6,0) ∨ k = (768,24377,7,0) ∨ k = (768,24377,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23568S3O0.box = b := Option.some.inj (sourceP768L23568S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L23568S3O0 p w inside
  · subst k
    have same : P768L23568S4O0.box = b := Option.some.inj (sourceP768L23568S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L23568S4O0 p w inside
  · subst k
    have same : P768L23568S5O0.box = b := Option.some.inj (sourceP768L23568S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L23568S5O0 p w inside
  · subst k
    have same : P768L23568S6O0.box = b := Option.some.inj (sourceP768L23568S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L23568S6O0 p w inside
  · subst k
    have same : P768L23568S7O0.box = b := Option.some.inj (sourceP768L23568S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L23568S7O0 p w inside
  · subst k
    have same : P768L23578S0O0.box = b := Option.some.inj (sourceP768L23578S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L23578S0O0 p w inside
  · subst k
    have same : P768L23680S0O0.box = b := Option.some.inj (sourceP768L23680S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L23680S0O0 p w inside
  · subst k
    have same : P768L23680S1O0.box = b := Option.some.inj (sourceP768L23680S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L23680S1O0 p w inside
  · subst k
    have same : P768L23831S3O0.box = b := Option.some.inj (sourceP768L23831S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L23831S3O0 p w inside
  · subst k
    have same : P768L24098S0O0.box = b := Option.some.inj (sourceP768L24098S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L24098S0O0 p w inside
  · subst k
    have same : P768L24098S1O0.box = b := Option.some.inj (sourceP768L24098S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L24098S1O0 p w inside
  · subst k
    have same : P768L24098S6O0.box = b := Option.some.inj (sourceP768L24098S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L24098S6O0 p w inside
  · subst k
    have same : P768L24228S2O0.box = b := Option.some.inj (sourceP768L24228S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L24228S2O0 p w inside
  · subst k
    have same : P768L24377S6O0.box = b := Option.some.inj (sourceP768L24377S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L24377S6O0 p w inside
  · subst k
    have same : P768L24377S7O0.box = b := Option.some.inj (sourceP768L24377S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L24377S7O0 p w inside
  · subst k
    have same : P768L24377S8O0.box = b := Option.some.inj (sourceP768L24377S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0053.rowP768L24377S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0053
