import Cloud.Route.Crop.AppliedLinksPart0768Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,398,0,0),P768L398S0O0.box),((768,398,1,0),P768L398S1O0.box),((768,398,2,0),P768L398S2O0.box),((768,538,0,0),P768L538S0O0.box),((768,538,1,0),P768L538S1O0.box),((768,538,2,0),P768L538S2O0.box),((768,741,1,0),P768L741S1O0.box),((768,741,2,0),P768L741S2O0.box),((768,1027,0,0),P768L1027S0O0.box),((768,1027,1,0),P768L1027S1O0.box),((768,1034,0,0),P768L1034S0O0.box),((768,1034,1,0),P768L1034S1O0.box),((768,1092,0,0),P768L1092S0O0.box),((768,1092,3,0),P768L1092S3O0.box),((768,1092,4,0),P768L1092S4O0.box),((768,1092,5,0),P768L1092S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L398S0O0 : source (768,398,0,0) = some P768L398S0O0.box := by decide +kernel
theorem sourceP768L398S1O0 : source (768,398,1,0) = some P768L398S1O0.box := by decide +kernel
theorem sourceP768L398S2O0 : source (768,398,2,0) = some P768L398S2O0.box := by decide +kernel
theorem sourceP768L538S0O0 : source (768,538,0,0) = some P768L538S0O0.box := by decide +kernel
theorem sourceP768L538S1O0 : source (768,538,1,0) = some P768L538S1O0.box := by decide +kernel
theorem sourceP768L538S2O0 : source (768,538,2,0) = some P768L538S2O0.box := by decide +kernel
theorem sourceP768L741S1O0 : source (768,741,1,0) = some P768L741S1O0.box := by decide +kernel
theorem sourceP768L741S2O0 : source (768,741,2,0) = some P768L741S2O0.box := by decide +kernel
theorem sourceP768L1027S0O0 : source (768,1027,0,0) = some P768L1027S0O0.box := by decide +kernel
theorem sourceP768L1027S1O0 : source (768,1027,1,0) = some P768L1027S1O0.box := by decide +kernel
theorem sourceP768L1034S0O0 : source (768,1034,0,0) = some P768L1034S0O0.box := by decide +kernel
theorem sourceP768L1034S1O0 : source (768,1034,1,0) = some P768L1034S1O0.box := by decide +kernel
theorem sourceP768L1092S0O0 : source (768,1092,0,0) = some P768L1092S0O0.box := by decide +kernel
theorem sourceP768L1092S3O0 : source (768,1092,3,0) = some P768L1092S3O0.box := by decide +kernel
theorem sourceP768L1092S4O0 : source (768,1092,4,0) = some P768L1092S4O0.box := by decide +kernel
theorem sourceP768L1092S5O0 : source (768,1092,5,0) = some P768L1092S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,398,0,0) ∨ k = (768,398,1,0) ∨ k = (768,398,2,0) ∨ k = (768,538,0,0) ∨ k = (768,538,1,0) ∨ k = (768,538,2,0) ∨ k = (768,741,1,0) ∨ k = (768,741,2,0) ∨ k = (768,1027,0,0) ∨ k = (768,1027,1,0) ∨ k = (768,1034,0,0) ∨ k = (768,1034,1,0) ∨ k = (768,1092,0,0) ∨ k = (768,1092,3,0) ∨ k = (768,1092,4,0) ∨ k = (768,1092,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L398S0O0.box = b := Option.some.inj (sourceP768L398S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L398S0O0 p w inside
  · subst k
    have same : P768L398S1O0.box = b := Option.some.inj (sourceP768L398S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L398S1O0 p w inside
  · subst k
    have same : P768L398S2O0.box = b := Option.some.inj (sourceP768L398S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L398S2O0 p w inside
  · subst k
    have same : P768L538S0O0.box = b := Option.some.inj (sourceP768L538S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L538S0O0 p w inside
  · subst k
    have same : P768L538S1O0.box = b := Option.some.inj (sourceP768L538S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L538S1O0 p w inside
  · subst k
    have same : P768L538S2O0.box = b := Option.some.inj (sourceP768L538S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L538S2O0 p w inside
  · subst k
    have same : P768L741S1O0.box = b := Option.some.inj (sourceP768L741S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L741S1O0 p w inside
  · subst k
    have same : P768L741S2O0.box = b := Option.some.inj (sourceP768L741S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L741S2O0 p w inside
  · subst k
    have same : P768L1027S0O0.box = b := Option.some.inj (sourceP768L1027S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L1027S0O0 p w inside
  · subst k
    have same : P768L1027S1O0.box = b := Option.some.inj (sourceP768L1027S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L1027S1O0 p w inside
  · subst k
    have same : P768L1034S0O0.box = b := Option.some.inj (sourceP768L1034S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L1034S0O0 p w inside
  · subst k
    have same : P768L1034S1O0.box = b := Option.some.inj (sourceP768L1034S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L1034S1O0 p w inside
  · subst k
    have same : P768L1092S0O0.box = b := Option.some.inj (sourceP768L1092S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L1092S0O0 p w inside
  · subst k
    have same : P768L1092S3O0.box = b := Option.some.inj (sourceP768L1092S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L1092S3O0 p w inside
  · subst k
    have same : P768L1092S4O0.box = b := Option.some.inj (sourceP768L1092S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L1092S4O0 p w inside
  · subst k
    have same : P768L1092S5O0.box = b := Option.some.inj (sourceP768L1092S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0001.rowP768L1092S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0001
