import Cloud.Route.Crop.AppliedLinksPart0768Block0135
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0135
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27584,26,0),P768L27584S26O0.box),((768,27586,0,0),P768L27586S0O0.box),((768,27586,1,0),P768L27586S1O0.box),((768,27586,2,0),P768L27586S2O0.box),((768,27586,5,0),P768L27586S5O0.box),((768,27586,10,0),P768L27586S10O0.box),((768,27587,3,0),P768L27587S3O0.box),((768,27588,1,0),P768L27588S1O0.box),((768,27588,2,0),P768L27588S2O0.box),((768,27588,4,0),P768L27588S4O0.box),((768,27588,5,0),P768L27588S5O0.box),((768,27588,6,0),P768L27588S6O0.box),((768,27588,7,0),P768L27588S7O0.box),((768,27588,8,0),P768L27588S8O0.box),((768,27590,1,0),P768L27590S1O0.box),((768,27590,4,0),P768L27590S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27584S26O0 : source (768,27584,26,0) = some P768L27584S26O0.box := by decide +kernel
theorem sourceP768L27586S0O0 : source (768,27586,0,0) = some P768L27586S0O0.box := by decide +kernel
theorem sourceP768L27586S1O0 : source (768,27586,1,0) = some P768L27586S1O0.box := by decide +kernel
theorem sourceP768L27586S2O0 : source (768,27586,2,0) = some P768L27586S2O0.box := by decide +kernel
theorem sourceP768L27586S5O0 : source (768,27586,5,0) = some P768L27586S5O0.box := by decide +kernel
theorem sourceP768L27586S10O0 : source (768,27586,10,0) = some P768L27586S10O0.box := by decide +kernel
theorem sourceP768L27587S3O0 : source (768,27587,3,0) = some P768L27587S3O0.box := by decide +kernel
theorem sourceP768L27588S1O0 : source (768,27588,1,0) = some P768L27588S1O0.box := by decide +kernel
theorem sourceP768L27588S2O0 : source (768,27588,2,0) = some P768L27588S2O0.box := by decide +kernel
theorem sourceP768L27588S4O0 : source (768,27588,4,0) = some P768L27588S4O0.box := by decide +kernel
theorem sourceP768L27588S5O0 : source (768,27588,5,0) = some P768L27588S5O0.box := by decide +kernel
theorem sourceP768L27588S6O0 : source (768,27588,6,0) = some P768L27588S6O0.box := by decide +kernel
theorem sourceP768L27588S7O0 : source (768,27588,7,0) = some P768L27588S7O0.box := by decide +kernel
theorem sourceP768L27588S8O0 : source (768,27588,8,0) = some P768L27588S8O0.box := by decide +kernel
theorem sourceP768L27590S1O0 : source (768,27590,1,0) = some P768L27590S1O0.box := by decide +kernel
theorem sourceP768L27590S4O0 : source (768,27590,4,0) = some P768L27590S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27584,26,0) ∨ k = (768,27586,0,0) ∨ k = (768,27586,1,0) ∨ k = (768,27586,2,0) ∨ k = (768,27586,5,0) ∨ k = (768,27586,10,0) ∨ k = (768,27587,3,0) ∨ k = (768,27588,1,0) ∨ k = (768,27588,2,0) ∨ k = (768,27588,4,0) ∨ k = (768,27588,5,0) ∨ k = (768,27588,6,0) ∨ k = (768,27588,7,0) ∨ k = (768,27588,8,0) ∨ k = (768,27590,1,0) ∨ k = (768,27590,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27584S26O0.box = b := Option.some.inj (sourceP768L27584S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27584S26O0 p w inside
  · subst k
    have same : P768L27586S0O0.box = b := Option.some.inj (sourceP768L27586S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27586S0O0 p w inside
  · subst k
    have same : P768L27586S1O0.box = b := Option.some.inj (sourceP768L27586S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27586S1O0 p w inside
  · subst k
    have same : P768L27586S2O0.box = b := Option.some.inj (sourceP768L27586S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27586S2O0 p w inside
  · subst k
    have same : P768L27586S5O0.box = b := Option.some.inj (sourceP768L27586S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27586S5O0 p w inside
  · subst k
    have same : P768L27586S10O0.box = b := Option.some.inj (sourceP768L27586S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27586S10O0 p w inside
  · subst k
    have same : P768L27587S3O0.box = b := Option.some.inj (sourceP768L27587S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27587S3O0 p w inside
  · subst k
    have same : P768L27588S1O0.box = b := Option.some.inj (sourceP768L27588S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27588S1O0 p w inside
  · subst k
    have same : P768L27588S2O0.box = b := Option.some.inj (sourceP768L27588S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27588S2O0 p w inside
  · subst k
    have same : P768L27588S4O0.box = b := Option.some.inj (sourceP768L27588S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27588S4O0 p w inside
  · subst k
    have same : P768L27588S5O0.box = b := Option.some.inj (sourceP768L27588S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27588S5O0 p w inside
  · subst k
    have same : P768L27588S6O0.box = b := Option.some.inj (sourceP768L27588S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27588S6O0 p w inside
  · subst k
    have same : P768L27588S7O0.box = b := Option.some.inj (sourceP768L27588S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27588S7O0 p w inside
  · subst k
    have same : P768L27588S8O0.box = b := Option.some.inj (sourceP768L27588S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27588S8O0 p w inside
  · subst k
    have same : P768L27590S1O0.box = b := Option.some.inj (sourceP768L27590S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27590S1O0 p w inside
  · subst k
    have same : P768L27590S4O0.box = b := Option.some.inj (sourceP768L27590S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0135.rowP768L27590S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0135
