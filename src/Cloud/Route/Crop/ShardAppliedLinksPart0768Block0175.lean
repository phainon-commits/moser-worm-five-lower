import Cloud.Route.Crop.AppliedLinksPart0768Block0175
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0175
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28688,4,0),P768L28688S4O0.box),((768,28689,2,0),P768L28689S2O0.box),((768,28696,0,0),P768L28696S0O0.box),((768,28700,2,0),P768L28700S2O0.box),((768,28701,2,0),P768L28701S2O0.box),((768,28708,0,0),P768L28708S0O0.box),((768,28722,0,0),P768L28722S0O0.box),((768,28722,1,0),P768L28722S1O0.box),((768,28722,9,0),P768L28722S9O0.box),((768,28722,10,0),P768L28722S10O0.box),((768,28731,3,0),P768L28731S3O0.box),((768,28742,2,0),P768L28742S2O0.box),((768,28773,7,0),P768L28773S7O0.box),((768,28773,8,0),P768L28773S8O0.box),((768,28773,9,0),P768L28773S9O0.box),((768,28773,10,0),P768L28773S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28688S4O0 : source (768,28688,4,0) = some P768L28688S4O0.box := by decide +kernel
theorem sourceP768L28689S2O0 : source (768,28689,2,0) = some P768L28689S2O0.box := by decide +kernel
theorem sourceP768L28696S0O0 : source (768,28696,0,0) = some P768L28696S0O0.box := by decide +kernel
theorem sourceP768L28700S2O0 : source (768,28700,2,0) = some P768L28700S2O0.box := by decide +kernel
theorem sourceP768L28701S2O0 : source (768,28701,2,0) = some P768L28701S2O0.box := by decide +kernel
theorem sourceP768L28708S0O0 : source (768,28708,0,0) = some P768L28708S0O0.box := by decide +kernel
theorem sourceP768L28722S0O0 : source (768,28722,0,0) = some P768L28722S0O0.box := by decide +kernel
theorem sourceP768L28722S1O0 : source (768,28722,1,0) = some P768L28722S1O0.box := by decide +kernel
theorem sourceP768L28722S9O0 : source (768,28722,9,0) = some P768L28722S9O0.box := by decide +kernel
theorem sourceP768L28722S10O0 : source (768,28722,10,0) = some P768L28722S10O0.box := by decide +kernel
theorem sourceP768L28731S3O0 : source (768,28731,3,0) = some P768L28731S3O0.box := by decide +kernel
theorem sourceP768L28742S2O0 : source (768,28742,2,0) = some P768L28742S2O0.box := by decide +kernel
theorem sourceP768L28773S7O0 : source (768,28773,7,0) = some P768L28773S7O0.box := by decide +kernel
theorem sourceP768L28773S8O0 : source (768,28773,8,0) = some P768L28773S8O0.box := by decide +kernel
theorem sourceP768L28773S9O0 : source (768,28773,9,0) = some P768L28773S9O0.box := by decide +kernel
theorem sourceP768L28773S10O0 : source (768,28773,10,0) = some P768L28773S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28688,4,0) ∨ k = (768,28689,2,0) ∨ k = (768,28696,0,0) ∨ k = (768,28700,2,0) ∨ k = (768,28701,2,0) ∨ k = (768,28708,0,0) ∨ k = (768,28722,0,0) ∨ k = (768,28722,1,0) ∨ k = (768,28722,9,0) ∨ k = (768,28722,10,0) ∨ k = (768,28731,3,0) ∨ k = (768,28742,2,0) ∨ k = (768,28773,7,0) ∨ k = (768,28773,8,0) ∨ k = (768,28773,9,0) ∨ k = (768,28773,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28688S4O0.box = b := Option.some.inj (sourceP768L28688S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28688S4O0 p w inside
  · subst k
    have same : P768L28689S2O0.box = b := Option.some.inj (sourceP768L28689S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28689S2O0 p w inside
  · subst k
    have same : P768L28696S0O0.box = b := Option.some.inj (sourceP768L28696S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28696S0O0 p w inside
  · subst k
    have same : P768L28700S2O0.box = b := Option.some.inj (sourceP768L28700S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28700S2O0 p w inside
  · subst k
    have same : P768L28701S2O0.box = b := Option.some.inj (sourceP768L28701S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28701S2O0 p w inside
  · subst k
    have same : P768L28708S0O0.box = b := Option.some.inj (sourceP768L28708S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28708S0O0 p w inside
  · subst k
    have same : P768L28722S0O0.box = b := Option.some.inj (sourceP768L28722S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28722S0O0 p w inside
  · subst k
    have same : P768L28722S1O0.box = b := Option.some.inj (sourceP768L28722S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28722S1O0 p w inside
  · subst k
    have same : P768L28722S9O0.box = b := Option.some.inj (sourceP768L28722S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28722S9O0 p w inside
  · subst k
    have same : P768L28722S10O0.box = b := Option.some.inj (sourceP768L28722S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28722S10O0 p w inside
  · subst k
    have same : P768L28731S3O0.box = b := Option.some.inj (sourceP768L28731S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28731S3O0 p w inside
  · subst k
    have same : P768L28742S2O0.box = b := Option.some.inj (sourceP768L28742S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28742S2O0 p w inside
  · subst k
    have same : P768L28773S7O0.box = b := Option.some.inj (sourceP768L28773S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28773S7O0 p w inside
  · subst k
    have same : P768L28773S8O0.box = b := Option.some.inj (sourceP768L28773S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28773S8O0 p w inside
  · subst k
    have same : P768L28773S9O0.box = b := Option.some.inj (sourceP768L28773S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28773S9O0 p w inside
  · subst k
    have same : P768L28773S10O0.box = b := Option.some.inj (sourceP768L28773S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0175.rowP768L28773S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0175
