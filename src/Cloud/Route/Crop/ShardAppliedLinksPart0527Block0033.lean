import Cloud.Route.Crop.AppliedLinksPart0527Block0033
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2554,25,0),P527L2554S25O0.box),((527,2563,1,0),P527L2563S1O0.box),((527,2577,0,0),P527L2577S0O0.box),((527,2577,1,0),P527L2577S1O0.box),((527,2577,3,0),P527L2577S3O0.box),((527,2577,5,0),P527L2577S5O0.box),((527,2605,0,0),P527L2605S0O0.box),((527,2605,1,0),P527L2605S1O0.box),((527,2605,5,0),P527L2605S5O0.box),((527,2605,6,0),P527L2605S6O0.box),((527,2613,6,0),P527L2613S6O0.box),((527,2613,7,0),P527L2613S7O0.box),((527,2613,12,0),P527L2613S12O0.box),((527,2613,22,0),P527L2613S22O0.box),((527,2613,24,0),P527L2613S24O0.box),((527,2613,25,0),P527L2613S25O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2554S25O0 : source (527,2554,25,0) = some P527L2554S25O0.box := by decide +kernel
theorem sourceP527L2563S1O0 : source (527,2563,1,0) = some P527L2563S1O0.box := by decide +kernel
theorem sourceP527L2577S0O0 : source (527,2577,0,0) = some P527L2577S0O0.box := by decide +kernel
theorem sourceP527L2577S1O0 : source (527,2577,1,0) = some P527L2577S1O0.box := by decide +kernel
theorem sourceP527L2577S3O0 : source (527,2577,3,0) = some P527L2577S3O0.box := by decide +kernel
theorem sourceP527L2577S5O0 : source (527,2577,5,0) = some P527L2577S5O0.box := by decide +kernel
theorem sourceP527L2605S0O0 : source (527,2605,0,0) = some P527L2605S0O0.box := by decide +kernel
theorem sourceP527L2605S1O0 : source (527,2605,1,0) = some P527L2605S1O0.box := by decide +kernel
theorem sourceP527L2605S5O0 : source (527,2605,5,0) = some P527L2605S5O0.box := by decide +kernel
theorem sourceP527L2605S6O0 : source (527,2605,6,0) = some P527L2605S6O0.box := by decide +kernel
theorem sourceP527L2613S6O0 : source (527,2613,6,0) = some P527L2613S6O0.box := by decide +kernel
theorem sourceP527L2613S7O0 : source (527,2613,7,0) = some P527L2613S7O0.box := by decide +kernel
theorem sourceP527L2613S12O0 : source (527,2613,12,0) = some P527L2613S12O0.box := by decide +kernel
theorem sourceP527L2613S22O0 : source (527,2613,22,0) = some P527L2613S22O0.box := by decide +kernel
theorem sourceP527L2613S24O0 : source (527,2613,24,0) = some P527L2613S24O0.box := by decide +kernel
theorem sourceP527L2613S25O0 : source (527,2613,25,0) = some P527L2613S25O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2554,25,0) ∨ k = (527,2563,1,0) ∨ k = (527,2577,0,0) ∨ k = (527,2577,1,0) ∨ k = (527,2577,3,0) ∨ k = (527,2577,5,0) ∨ k = (527,2605,0,0) ∨ k = (527,2605,1,0) ∨ k = (527,2605,5,0) ∨ k = (527,2605,6,0) ∨ k = (527,2613,6,0) ∨ k = (527,2613,7,0) ∨ k = (527,2613,12,0) ∨ k = (527,2613,22,0) ∨ k = (527,2613,24,0) ∨ k = (527,2613,25,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2554S25O0.box = b := Option.some.inj (sourceP527L2554S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2554S25O0 p w inside
  · subst k
    have same : P527L2563S1O0.box = b := Option.some.inj (sourceP527L2563S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2563S1O0 p w inside
  · subst k
    have same : P527L2577S0O0.box = b := Option.some.inj (sourceP527L2577S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2577S0O0 p w inside
  · subst k
    have same : P527L2577S1O0.box = b := Option.some.inj (sourceP527L2577S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2577S1O0 p w inside
  · subst k
    have same : P527L2577S3O0.box = b := Option.some.inj (sourceP527L2577S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2577S3O0 p w inside
  · subst k
    have same : P527L2577S5O0.box = b := Option.some.inj (sourceP527L2577S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2577S5O0 p w inside
  · subst k
    have same : P527L2605S0O0.box = b := Option.some.inj (sourceP527L2605S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2605S0O0 p w inside
  · subst k
    have same : P527L2605S1O0.box = b := Option.some.inj (sourceP527L2605S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2605S1O0 p w inside
  · subst k
    have same : P527L2605S5O0.box = b := Option.some.inj (sourceP527L2605S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2605S5O0 p w inside
  · subst k
    have same : P527L2605S6O0.box = b := Option.some.inj (sourceP527L2605S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2605S6O0 p w inside
  · subst k
    have same : P527L2613S6O0.box = b := Option.some.inj (sourceP527L2613S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2613S6O0 p w inside
  · subst k
    have same : P527L2613S7O0.box = b := Option.some.inj (sourceP527L2613S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2613S7O0 p w inside
  · subst k
    have same : P527L2613S12O0.box = b := Option.some.inj (sourceP527L2613S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2613S12O0 p w inside
  · subst k
    have same : P527L2613S22O0.box = b := Option.some.inj (sourceP527L2613S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2613S22O0 p w inside
  · subst k
    have same : P527L2613S24O0.box = b := Option.some.inj (sourceP527L2613S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2613S24O0 p w inside
  · subst k
    have same : P527L2613S25O0.box = b := Option.some.inj (sourceP527L2613S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0033.rowP527L2613S25O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0033
