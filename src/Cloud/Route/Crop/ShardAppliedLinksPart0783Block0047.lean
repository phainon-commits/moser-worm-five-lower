import Cloud.Route.Crop.AppliedLinksPart0783Block0047
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,6237,0,0),P783L6237S0O0.box),((783,6237,1,0),P783L6237S1O0.box),((783,6237,2,0),P783L6237S2O0.box),((783,6237,3,0),P783L6237S3O0.box),((783,6237,4,0),P783L6237S4O0.box),((783,6237,5,0),P783L6237S5O0.box),((783,6374,0,0),P783L6374S0O0.box),((783,6374,1,0),P783L6374S1O0.box),((783,6374,2,0),P783L6374S2O0.box),((783,6374,3,0),P783L6374S3O0.box),((783,6438,0,0),P783L6438S0O0.box),((783,6438,1,0),P783L6438S1O0.box),((783,6444,0,0),P783L6444S0O0.box),((783,6457,0,0),P783L6457S0O0.box),((783,6457,1,0),P783L6457S1O0.box),((783,6457,2,0),P783L6457S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L6237S0O0 : source (783,6237,0,0) = some P783L6237S0O0.box := by decide +kernel
theorem sourceP783L6237S1O0 : source (783,6237,1,0) = some P783L6237S1O0.box := by decide +kernel
theorem sourceP783L6237S2O0 : source (783,6237,2,0) = some P783L6237S2O0.box := by decide +kernel
theorem sourceP783L6237S3O0 : source (783,6237,3,0) = some P783L6237S3O0.box := by decide +kernel
theorem sourceP783L6237S4O0 : source (783,6237,4,0) = some P783L6237S4O0.box := by decide +kernel
theorem sourceP783L6237S5O0 : source (783,6237,5,0) = some P783L6237S5O0.box := by decide +kernel
theorem sourceP783L6374S0O0 : source (783,6374,0,0) = some P783L6374S0O0.box := by decide +kernel
theorem sourceP783L6374S1O0 : source (783,6374,1,0) = some P783L6374S1O0.box := by decide +kernel
theorem sourceP783L6374S2O0 : source (783,6374,2,0) = some P783L6374S2O0.box := by decide +kernel
theorem sourceP783L6374S3O0 : source (783,6374,3,0) = some P783L6374S3O0.box := by decide +kernel
theorem sourceP783L6438S0O0 : source (783,6438,0,0) = some P783L6438S0O0.box := by decide +kernel
theorem sourceP783L6438S1O0 : source (783,6438,1,0) = some P783L6438S1O0.box := by decide +kernel
theorem sourceP783L6444S0O0 : source (783,6444,0,0) = some P783L6444S0O0.box := by decide +kernel
theorem sourceP783L6457S0O0 : source (783,6457,0,0) = some P783L6457S0O0.box := by decide +kernel
theorem sourceP783L6457S1O0 : source (783,6457,1,0) = some P783L6457S1O0.box := by decide +kernel
theorem sourceP783L6457S2O0 : source (783,6457,2,0) = some P783L6457S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,6237,0,0) ∨ k = (783,6237,1,0) ∨ k = (783,6237,2,0) ∨ k = (783,6237,3,0) ∨ k = (783,6237,4,0) ∨ k = (783,6237,5,0) ∨ k = (783,6374,0,0) ∨ k = (783,6374,1,0) ∨ k = (783,6374,2,0) ∨ k = (783,6374,3,0) ∨ k = (783,6438,0,0) ∨ k = (783,6438,1,0) ∨ k = (783,6444,0,0) ∨ k = (783,6457,0,0) ∨ k = (783,6457,1,0) ∨ k = (783,6457,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L6237S0O0.box = b := Option.some.inj (sourceP783L6237S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6237S0O0 p w inside
  · subst k
    have same : P783L6237S1O0.box = b := Option.some.inj (sourceP783L6237S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6237S1O0 p w inside
  · subst k
    have same : P783L6237S2O0.box = b := Option.some.inj (sourceP783L6237S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6237S2O0 p w inside
  · subst k
    have same : P783L6237S3O0.box = b := Option.some.inj (sourceP783L6237S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6237S3O0 p w inside
  · subst k
    have same : P783L6237S4O0.box = b := Option.some.inj (sourceP783L6237S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6237S4O0 p w inside
  · subst k
    have same : P783L6237S5O0.box = b := Option.some.inj (sourceP783L6237S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6237S5O0 p w inside
  · subst k
    have same : P783L6374S0O0.box = b := Option.some.inj (sourceP783L6374S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6374S0O0 p w inside
  · subst k
    have same : P783L6374S1O0.box = b := Option.some.inj (sourceP783L6374S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6374S1O0 p w inside
  · subst k
    have same : P783L6374S2O0.box = b := Option.some.inj (sourceP783L6374S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6374S2O0 p w inside
  · subst k
    have same : P783L6374S3O0.box = b := Option.some.inj (sourceP783L6374S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6374S3O0 p w inside
  · subst k
    have same : P783L6438S0O0.box = b := Option.some.inj (sourceP783L6438S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6438S0O0 p w inside
  · subst k
    have same : P783L6438S1O0.box = b := Option.some.inj (sourceP783L6438S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6438S1O0 p w inside
  · subst k
    have same : P783L6444S0O0.box = b := Option.some.inj (sourceP783L6444S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6444S0O0 p w inside
  · subst k
    have same : P783L6457S0O0.box = b := Option.some.inj (sourceP783L6457S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6457S0O0 p w inside
  · subst k
    have same : P783L6457S1O0.box = b := Option.some.inj (sourceP783L6457S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6457S1O0 p w inside
  · subst k
    have same : P783L6457S2O0.box = b := Option.some.inj (sourceP783L6457S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0047.rowP783L6457S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0047
