import Cloud.Route.Crop.AppliedLinksPart0590Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0590Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((590,52,0,0),P590L52S0O0.box),((590,52,2,0),P590L52S2O0.box),((590,52,11,0),P590L52S11O0.box),((590,52,12,0),P590L52S12O0.box),((590,63,0,0),P590L63S0O0.box),((590,63,1,0),P590L63S1O0.box),((590,70,0,0),P590L70S0O0.box),((590,70,1,0),P590L70S1O0.box),((590,70,2,0),P590L70S2O0.box),((590,70,3,0),P590L70S3O0.box),((590,70,5,0),P590L70S5O0.box),((590,73,0,0),P590L73S0O0.box),((590,73,1,0),P590L73S1O0.box),((590,73,2,0),P590L73S2O0.box),((590,73,3,0),P590L73S3O0.box),((590,73,4,0),P590L73S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP590L52S0O0 : source (590,52,0,0) = some P590L52S0O0.box := by decide +kernel
theorem sourceP590L52S2O0 : source (590,52,2,0) = some P590L52S2O0.box := by decide +kernel
theorem sourceP590L52S11O0 : source (590,52,11,0) = some P590L52S11O0.box := by decide +kernel
theorem sourceP590L52S12O0 : source (590,52,12,0) = some P590L52S12O0.box := by decide +kernel
theorem sourceP590L63S0O0 : source (590,63,0,0) = some P590L63S0O0.box := by decide +kernel
theorem sourceP590L63S1O0 : source (590,63,1,0) = some P590L63S1O0.box := by decide +kernel
theorem sourceP590L70S0O0 : source (590,70,0,0) = some P590L70S0O0.box := by decide +kernel
theorem sourceP590L70S1O0 : source (590,70,1,0) = some P590L70S1O0.box := by decide +kernel
theorem sourceP590L70S2O0 : source (590,70,2,0) = some P590L70S2O0.box := by decide +kernel
theorem sourceP590L70S3O0 : source (590,70,3,0) = some P590L70S3O0.box := by decide +kernel
theorem sourceP590L70S5O0 : source (590,70,5,0) = some P590L70S5O0.box := by decide +kernel
theorem sourceP590L73S0O0 : source (590,73,0,0) = some P590L73S0O0.box := by decide +kernel
theorem sourceP590L73S1O0 : source (590,73,1,0) = some P590L73S1O0.box := by decide +kernel
theorem sourceP590L73S2O0 : source (590,73,2,0) = some P590L73S2O0.box := by decide +kernel
theorem sourceP590L73S3O0 : source (590,73,3,0) = some P590L73S3O0.box := by decide +kernel
theorem sourceP590L73S4O0 : source (590,73,4,0) = some P590L73S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (590,52,0,0) ∨ k = (590,52,2,0) ∨ k = (590,52,11,0) ∨ k = (590,52,12,0) ∨ k = (590,63,0,0) ∨ k = (590,63,1,0) ∨ k = (590,70,0,0) ∨ k = (590,70,1,0) ∨ k = (590,70,2,0) ∨ k = (590,70,3,0) ∨ k = (590,70,5,0) ∨ k = (590,73,0,0) ∨ k = (590,73,1,0) ∨ k = (590,73,2,0) ∨ k = (590,73,3,0) ∨ k = (590,73,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0590.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P590L52S0O0.box = b := Option.some.inj (sourceP590L52S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L52S0O0 p w inside
  · subst k
    have same : P590L52S2O0.box = b := Option.some.inj (sourceP590L52S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L52S2O0 p w inside
  · subst k
    have same : P590L52S11O0.box = b := Option.some.inj (sourceP590L52S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L52S11O0 p w inside
  · subst k
    have same : P590L52S12O0.box = b := Option.some.inj (sourceP590L52S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L52S12O0 p w inside
  · subst k
    have same : P590L63S0O0.box = b := Option.some.inj (sourceP590L63S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L63S0O0 p w inside
  · subst k
    have same : P590L63S1O0.box = b := Option.some.inj (sourceP590L63S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L63S1O0 p w inside
  · subst k
    have same : P590L70S0O0.box = b := Option.some.inj (sourceP590L70S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L70S0O0 p w inside
  · subst k
    have same : P590L70S1O0.box = b := Option.some.inj (sourceP590L70S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L70S1O0 p w inside
  · subst k
    have same : P590L70S2O0.box = b := Option.some.inj (sourceP590L70S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L70S2O0 p w inside
  · subst k
    have same : P590L70S3O0.box = b := Option.some.inj (sourceP590L70S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L70S3O0 p w inside
  · subst k
    have same : P590L70S5O0.box = b := Option.some.inj (sourceP590L70S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L70S5O0 p w inside
  · subst k
    have same : P590L73S0O0.box = b := Option.some.inj (sourceP590L73S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L73S0O0 p w inside
  · subst k
    have same : P590L73S1O0.box = b := Option.some.inj (sourceP590L73S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L73S1O0 p w inside
  · subst k
    have same : P590L73S2O0.box = b := Option.some.inj (sourceP590L73S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L73S2O0 p w inside
  · subst k
    have same : P590L73S3O0.box = b := Option.some.inj (sourceP590L73S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L73S3O0 p w inside
  · subst k
    have same : P590L73S4O0.box = b := Option.some.inj (sourceP590L73S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0590Block0000.rowP590L73S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0590Block0000
