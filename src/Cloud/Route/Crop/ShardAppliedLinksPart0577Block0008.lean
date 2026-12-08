import Cloud.Route.Crop.AppliedLinksPart0577Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,576,1,0),P577L576S1O0.box),((577,576,2,0),P577L576S2O0.box),((577,579,0,0),P577L579S0O0.box),((577,579,1,0),P577L579S1O0.box),((577,579,2,0),P577L579S2O0.box),((577,579,3,0),P577L579S3O0.box),((577,579,4,0),P577L579S4O0.box),((577,580,9,0),P577L580S9O0.box),((577,581,11,0),P577L581S11O0.box),((577,582,0,0),P577L582S0O0.box),((577,582,1,0),P577L582S1O0.box),((577,582,2,0),P577L582S2O0.box),((577,583,0,0),P577L583S0O0.box),((577,583,1,0),P577L583S1O0.box),((577,583,2,0),P577L583S2O0.box),((577,584,2,0),P577L584S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L576S1O0 : source (577,576,1,0) = some P577L576S1O0.box := by decide +kernel
theorem sourceP577L576S2O0 : source (577,576,2,0) = some P577L576S2O0.box := by decide +kernel
theorem sourceP577L579S0O0 : source (577,579,0,0) = some P577L579S0O0.box := by decide +kernel
theorem sourceP577L579S1O0 : source (577,579,1,0) = some P577L579S1O0.box := by decide +kernel
theorem sourceP577L579S2O0 : source (577,579,2,0) = some P577L579S2O0.box := by decide +kernel
theorem sourceP577L579S3O0 : source (577,579,3,0) = some P577L579S3O0.box := by decide +kernel
theorem sourceP577L579S4O0 : source (577,579,4,0) = some P577L579S4O0.box := by decide +kernel
theorem sourceP577L580S9O0 : source (577,580,9,0) = some P577L580S9O0.box := by decide +kernel
theorem sourceP577L581S11O0 : source (577,581,11,0) = some P577L581S11O0.box := by decide +kernel
theorem sourceP577L582S0O0 : source (577,582,0,0) = some P577L582S0O0.box := by decide +kernel
theorem sourceP577L582S1O0 : source (577,582,1,0) = some P577L582S1O0.box := by decide +kernel
theorem sourceP577L582S2O0 : source (577,582,2,0) = some P577L582S2O0.box := by decide +kernel
theorem sourceP577L583S0O0 : source (577,583,0,0) = some P577L583S0O0.box := by decide +kernel
theorem sourceP577L583S1O0 : source (577,583,1,0) = some P577L583S1O0.box := by decide +kernel
theorem sourceP577L583S2O0 : source (577,583,2,0) = some P577L583S2O0.box := by decide +kernel
theorem sourceP577L584S2O0 : source (577,584,2,0) = some P577L584S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,576,1,0) ∨ k = (577,576,2,0) ∨ k = (577,579,0,0) ∨ k = (577,579,1,0) ∨ k = (577,579,2,0) ∨ k = (577,579,3,0) ∨ k = (577,579,4,0) ∨ k = (577,580,9,0) ∨ k = (577,581,11,0) ∨ k = (577,582,0,0) ∨ k = (577,582,1,0) ∨ k = (577,582,2,0) ∨ k = (577,583,0,0) ∨ k = (577,583,1,0) ∨ k = (577,583,2,0) ∨ k = (577,584,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L576S1O0.box = b := Option.some.inj (sourceP577L576S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L576S1O0 p w inside
  · subst k
    have same : P577L576S2O0.box = b := Option.some.inj (sourceP577L576S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L576S2O0 p w inside
  · subst k
    have same : P577L579S0O0.box = b := Option.some.inj (sourceP577L579S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L579S0O0 p w inside
  · subst k
    have same : P577L579S1O0.box = b := Option.some.inj (sourceP577L579S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L579S1O0 p w inside
  · subst k
    have same : P577L579S2O0.box = b := Option.some.inj (sourceP577L579S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L579S2O0 p w inside
  · subst k
    have same : P577L579S3O0.box = b := Option.some.inj (sourceP577L579S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L579S3O0 p w inside
  · subst k
    have same : P577L579S4O0.box = b := Option.some.inj (sourceP577L579S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L579S4O0 p w inside
  · subst k
    have same : P577L580S9O0.box = b := Option.some.inj (sourceP577L580S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L580S9O0 p w inside
  · subst k
    have same : P577L581S11O0.box = b := Option.some.inj (sourceP577L581S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L581S11O0 p w inside
  · subst k
    have same : P577L582S0O0.box = b := Option.some.inj (sourceP577L582S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L582S0O0 p w inside
  · subst k
    have same : P577L582S1O0.box = b := Option.some.inj (sourceP577L582S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L582S1O0 p w inside
  · subst k
    have same : P577L582S2O0.box = b := Option.some.inj (sourceP577L582S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L582S2O0 p w inside
  · subst k
    have same : P577L583S0O0.box = b := Option.some.inj (sourceP577L583S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L583S0O0 p w inside
  · subst k
    have same : P577L583S1O0.box = b := Option.some.inj (sourceP577L583S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L583S1O0 p w inside
  · subst k
    have same : P577L583S2O0.box = b := Option.some.inj (sourceP577L583S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L583S2O0 p w inside
  · subst k
    have same : P577L584S2O0.box = b := Option.some.inj (sourceP577L584S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0008.rowP577L584S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0008
