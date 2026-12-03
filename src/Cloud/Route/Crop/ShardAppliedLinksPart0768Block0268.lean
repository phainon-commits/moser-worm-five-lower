import Cloud.Route.Crop.AppliedLinksPart0768Block0268
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0268
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34870,18,0),P768L34870S18O0.box),((768,34870,19,0),P768L34870S19O0.box),((768,34870,20,0),P768L34870S20O0.box),((768,34870,21,0),P768L34870S21O0.box),((768,34871,0,0),P768L34871S0O0.box),((768,34871,7,0),P768L34871S7O0.box),((768,34871,8,0),P768L34871S8O0.box),((768,34871,10,0),P768L34871S10O0.box),((768,34871,11,0),P768L34871S11O0.box),((768,34871,18,0),P768L34871S18O0.box),((768,34871,19,0),P768L34871S19O0.box),((768,34871,20,0),P768L34871S20O0.box),((768,34871,21,0),P768L34871S21O0.box),((768,34871,22,0),P768L34871S22O0.box),((768,34871,25,0),P768L34871S25O0.box),((768,34871,26,0),P768L34871S26O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34870S18O0 : source (768,34870,18,0) = some P768L34870S18O0.box := by decide +kernel
theorem sourceP768L34870S19O0 : source (768,34870,19,0) = some P768L34870S19O0.box := by decide +kernel
theorem sourceP768L34870S20O0 : source (768,34870,20,0) = some P768L34870S20O0.box := by decide +kernel
theorem sourceP768L34870S21O0 : source (768,34870,21,0) = some P768L34870S21O0.box := by decide +kernel
theorem sourceP768L34871S0O0 : source (768,34871,0,0) = some P768L34871S0O0.box := by decide +kernel
theorem sourceP768L34871S7O0 : source (768,34871,7,0) = some P768L34871S7O0.box := by decide +kernel
theorem sourceP768L34871S8O0 : source (768,34871,8,0) = some P768L34871S8O0.box := by decide +kernel
theorem sourceP768L34871S10O0 : source (768,34871,10,0) = some P768L34871S10O0.box := by decide +kernel
theorem sourceP768L34871S11O0 : source (768,34871,11,0) = some P768L34871S11O0.box := by decide +kernel
theorem sourceP768L34871S18O0 : source (768,34871,18,0) = some P768L34871S18O0.box := by decide +kernel
theorem sourceP768L34871S19O0 : source (768,34871,19,0) = some P768L34871S19O0.box := by decide +kernel
theorem sourceP768L34871S20O0 : source (768,34871,20,0) = some P768L34871S20O0.box := by decide +kernel
theorem sourceP768L34871S21O0 : source (768,34871,21,0) = some P768L34871S21O0.box := by decide +kernel
theorem sourceP768L34871S22O0 : source (768,34871,22,0) = some P768L34871S22O0.box := by decide +kernel
theorem sourceP768L34871S25O0 : source (768,34871,25,0) = some P768L34871S25O0.box := by decide +kernel
theorem sourceP768L34871S26O0 : source (768,34871,26,0) = some P768L34871S26O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34870,18,0) ∨ k = (768,34870,19,0) ∨ k = (768,34870,20,0) ∨ k = (768,34870,21,0) ∨ k = (768,34871,0,0) ∨ k = (768,34871,7,0) ∨ k = (768,34871,8,0) ∨ k = (768,34871,10,0) ∨ k = (768,34871,11,0) ∨ k = (768,34871,18,0) ∨ k = (768,34871,19,0) ∨ k = (768,34871,20,0) ∨ k = (768,34871,21,0) ∨ k = (768,34871,22,0) ∨ k = (768,34871,25,0) ∨ k = (768,34871,26,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34870S18O0.box = b := Option.some.inj (sourceP768L34870S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34870S18O0 p w inside
  · subst k
    have same : P768L34870S19O0.box = b := Option.some.inj (sourceP768L34870S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34870S19O0 p w inside
  · subst k
    have same : P768L34870S20O0.box = b := Option.some.inj (sourceP768L34870S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34870S20O0 p w inside
  · subst k
    have same : P768L34870S21O0.box = b := Option.some.inj (sourceP768L34870S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34870S21O0 p w inside
  · subst k
    have same : P768L34871S0O0.box = b := Option.some.inj (sourceP768L34871S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S0O0 p w inside
  · subst k
    have same : P768L34871S7O0.box = b := Option.some.inj (sourceP768L34871S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S7O0 p w inside
  · subst k
    have same : P768L34871S8O0.box = b := Option.some.inj (sourceP768L34871S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S8O0 p w inside
  · subst k
    have same : P768L34871S10O0.box = b := Option.some.inj (sourceP768L34871S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S10O0 p w inside
  · subst k
    have same : P768L34871S11O0.box = b := Option.some.inj (sourceP768L34871S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S11O0 p w inside
  · subst k
    have same : P768L34871S18O0.box = b := Option.some.inj (sourceP768L34871S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S18O0 p w inside
  · subst k
    have same : P768L34871S19O0.box = b := Option.some.inj (sourceP768L34871S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S19O0 p w inside
  · subst k
    have same : P768L34871S20O0.box = b := Option.some.inj (sourceP768L34871S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S20O0 p w inside
  · subst k
    have same : P768L34871S21O0.box = b := Option.some.inj (sourceP768L34871S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S21O0 p w inside
  · subst k
    have same : P768L34871S22O0.box = b := Option.some.inj (sourceP768L34871S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S22O0 p w inside
  · subst k
    have same : P768L34871S25O0.box = b := Option.some.inj (sourceP768L34871S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S25O0 p w inside
  · subst k
    have same : P768L34871S26O0.box = b := Option.some.inj (sourceP768L34871S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0268.rowP768L34871S26O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0268
