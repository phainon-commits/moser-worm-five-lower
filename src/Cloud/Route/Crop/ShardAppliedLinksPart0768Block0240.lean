import Cloud.Route.Crop.AppliedLinksPart0768Block0240
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0240
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,31038,3,0),P768L31038S3O0.box),((768,31038,5,0),P768L31038S5O0.box),((768,31038,12,0),P768L31038S12O0.box),((768,31042,0,0),P768L31042S0O0.box),((768,31054,6,0),P768L31054S6O0.box),((768,31054,23,0),P768L31054S23O0.box),((768,31054,24,0),P768L31054S24O0.box),((768,31055,16,0),P768L31055S16O0.box),((768,31055,17,0),P768L31055S17O0.box),((768,31055,20,0),P768L31055S20O0.box),((768,31055,21,0),P768L31055S21O0.box),((768,31061,8,0),P768L31061S8O0.box),((768,31062,0,0),P768L31062S0O0.box),((768,31062,2,0),P768L31062S2O0.box),((768,31062,4,0),P768L31062S4O0.box),((768,31062,10,0),P768L31062S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L31038S3O0 : source (768,31038,3,0) = some P768L31038S3O0.box := by decide +kernel
theorem sourceP768L31038S5O0 : source (768,31038,5,0) = some P768L31038S5O0.box := by decide +kernel
theorem sourceP768L31038S12O0 : source (768,31038,12,0) = some P768L31038S12O0.box := by decide +kernel
theorem sourceP768L31042S0O0 : source (768,31042,0,0) = some P768L31042S0O0.box := by decide +kernel
theorem sourceP768L31054S6O0 : source (768,31054,6,0) = some P768L31054S6O0.box := by decide +kernel
theorem sourceP768L31054S23O0 : source (768,31054,23,0) = some P768L31054S23O0.box := by decide +kernel
theorem sourceP768L31054S24O0 : source (768,31054,24,0) = some P768L31054S24O0.box := by decide +kernel
theorem sourceP768L31055S16O0 : source (768,31055,16,0) = some P768L31055S16O0.box := by decide +kernel
theorem sourceP768L31055S17O0 : source (768,31055,17,0) = some P768L31055S17O0.box := by decide +kernel
theorem sourceP768L31055S20O0 : source (768,31055,20,0) = some P768L31055S20O0.box := by decide +kernel
theorem sourceP768L31055S21O0 : source (768,31055,21,0) = some P768L31055S21O0.box := by decide +kernel
theorem sourceP768L31061S8O0 : source (768,31061,8,0) = some P768L31061S8O0.box := by decide +kernel
theorem sourceP768L31062S0O0 : source (768,31062,0,0) = some P768L31062S0O0.box := by decide +kernel
theorem sourceP768L31062S2O0 : source (768,31062,2,0) = some P768L31062S2O0.box := by decide +kernel
theorem sourceP768L31062S4O0 : source (768,31062,4,0) = some P768L31062S4O0.box := by decide +kernel
theorem sourceP768L31062S10O0 : source (768,31062,10,0) = some P768L31062S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,31038,3,0) ∨ k = (768,31038,5,0) ∨ k = (768,31038,12,0) ∨ k = (768,31042,0,0) ∨ k = (768,31054,6,0) ∨ k = (768,31054,23,0) ∨ k = (768,31054,24,0) ∨ k = (768,31055,16,0) ∨ k = (768,31055,17,0) ∨ k = (768,31055,20,0) ∨ k = (768,31055,21,0) ∨ k = (768,31061,8,0) ∨ k = (768,31062,0,0) ∨ k = (768,31062,2,0) ∨ k = (768,31062,4,0) ∨ k = (768,31062,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L31038S3O0.box = b := Option.some.inj (sourceP768L31038S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31038S3O0 p w inside
  · subst k
    have same : P768L31038S5O0.box = b := Option.some.inj (sourceP768L31038S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31038S5O0 p w inside
  · subst k
    have same : P768L31038S12O0.box = b := Option.some.inj (sourceP768L31038S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31038S12O0 p w inside
  · subst k
    have same : P768L31042S0O0.box = b := Option.some.inj (sourceP768L31042S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31042S0O0 p w inside
  · subst k
    have same : P768L31054S6O0.box = b := Option.some.inj (sourceP768L31054S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31054S6O0 p w inside
  · subst k
    have same : P768L31054S23O0.box = b := Option.some.inj (sourceP768L31054S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31054S23O0 p w inside
  · subst k
    have same : P768L31054S24O0.box = b := Option.some.inj (sourceP768L31054S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31054S24O0 p w inside
  · subst k
    have same : P768L31055S16O0.box = b := Option.some.inj (sourceP768L31055S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31055S16O0 p w inside
  · subst k
    have same : P768L31055S17O0.box = b := Option.some.inj (sourceP768L31055S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31055S17O0 p w inside
  · subst k
    have same : P768L31055S20O0.box = b := Option.some.inj (sourceP768L31055S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31055S20O0 p w inside
  · subst k
    have same : P768L31055S21O0.box = b := Option.some.inj (sourceP768L31055S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31055S21O0 p w inside
  · subst k
    have same : P768L31061S8O0.box = b := Option.some.inj (sourceP768L31061S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31061S8O0 p w inside
  · subst k
    have same : P768L31062S0O0.box = b := Option.some.inj (sourceP768L31062S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31062S0O0 p w inside
  · subst k
    have same : P768L31062S2O0.box = b := Option.some.inj (sourceP768L31062S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31062S2O0 p w inside
  · subst k
    have same : P768L31062S4O0.box = b := Option.some.inj (sourceP768L31062S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31062S4O0 p w inside
  · subst k
    have same : P768L31062S10O0.box = b := Option.some.inj (sourceP768L31062S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0240.rowP768L31062S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0240
