import Cloud.Route.Crop.AppliedLinksPart0625Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,1624,1,0),P625L1624S1O0.box),((625,1644,0,0),P625L1644S0O0.box),((625,1644,1,0),P625L1644S1O0.box),((625,1644,2,0),P625L1644S2O0.box),((625,1644,3,0),P625L1644S3O0.box),((625,1644,4,0),P625L1644S4O0.box),((625,1648,0,0),P625L1648S0O0.box),((625,1648,1,0),P625L1648S1O0.box),((625,1648,2,0),P625L1648S2O0.box),((625,1648,3,0),P625L1648S3O0.box),((625,1649,0,0),P625L1649S0O0.box),((625,1649,2,0),P625L1649S2O0.box),((625,1649,3,0),P625L1649S3O0.box),((625,1649,4,0),P625L1649S4O0.box),((625,1649,5,0),P625L1649S5O0.box),((625,1649,6,0),P625L1649S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L1624S1O0 : source (625,1624,1,0) = some P625L1624S1O0.box := by decide +kernel
theorem sourceP625L1644S0O0 : source (625,1644,0,0) = some P625L1644S0O0.box := by decide +kernel
theorem sourceP625L1644S1O0 : source (625,1644,1,0) = some P625L1644S1O0.box := by decide +kernel
theorem sourceP625L1644S2O0 : source (625,1644,2,0) = some P625L1644S2O0.box := by decide +kernel
theorem sourceP625L1644S3O0 : source (625,1644,3,0) = some P625L1644S3O0.box := by decide +kernel
theorem sourceP625L1644S4O0 : source (625,1644,4,0) = some P625L1644S4O0.box := by decide +kernel
theorem sourceP625L1648S0O0 : source (625,1648,0,0) = some P625L1648S0O0.box := by decide +kernel
theorem sourceP625L1648S1O0 : source (625,1648,1,0) = some P625L1648S1O0.box := by decide +kernel
theorem sourceP625L1648S2O0 : source (625,1648,2,0) = some P625L1648S2O0.box := by decide +kernel
theorem sourceP625L1648S3O0 : source (625,1648,3,0) = some P625L1648S3O0.box := by decide +kernel
theorem sourceP625L1649S0O0 : source (625,1649,0,0) = some P625L1649S0O0.box := by decide +kernel
theorem sourceP625L1649S2O0 : source (625,1649,2,0) = some P625L1649S2O0.box := by decide +kernel
theorem sourceP625L1649S3O0 : source (625,1649,3,0) = some P625L1649S3O0.box := by decide +kernel
theorem sourceP625L1649S4O0 : source (625,1649,4,0) = some P625L1649S4O0.box := by decide +kernel
theorem sourceP625L1649S5O0 : source (625,1649,5,0) = some P625L1649S5O0.box := by decide +kernel
theorem sourceP625L1649S6O0 : source (625,1649,6,0) = some P625L1649S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,1624,1,0) ∨ k = (625,1644,0,0) ∨ k = (625,1644,1,0) ∨ k = (625,1644,2,0) ∨ k = (625,1644,3,0) ∨ k = (625,1644,4,0) ∨ k = (625,1648,0,0) ∨ k = (625,1648,1,0) ∨ k = (625,1648,2,0) ∨ k = (625,1648,3,0) ∨ k = (625,1649,0,0) ∨ k = (625,1649,2,0) ∨ k = (625,1649,3,0) ∨ k = (625,1649,4,0) ∨ k = (625,1649,5,0) ∨ k = (625,1649,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L1624S1O0.box = b := Option.some.inj (sourceP625L1624S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1624S1O0 p w inside
  · subst k
    have same : P625L1644S0O0.box = b := Option.some.inj (sourceP625L1644S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1644S0O0 p w inside
  · subst k
    have same : P625L1644S1O0.box = b := Option.some.inj (sourceP625L1644S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1644S1O0 p w inside
  · subst k
    have same : P625L1644S2O0.box = b := Option.some.inj (sourceP625L1644S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1644S2O0 p w inside
  · subst k
    have same : P625L1644S3O0.box = b := Option.some.inj (sourceP625L1644S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1644S3O0 p w inside
  · subst k
    have same : P625L1644S4O0.box = b := Option.some.inj (sourceP625L1644S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1644S4O0 p w inside
  · subst k
    have same : P625L1648S0O0.box = b := Option.some.inj (sourceP625L1648S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1648S0O0 p w inside
  · subst k
    have same : P625L1648S1O0.box = b := Option.some.inj (sourceP625L1648S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1648S1O0 p w inside
  · subst k
    have same : P625L1648S2O0.box = b := Option.some.inj (sourceP625L1648S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1648S2O0 p w inside
  · subst k
    have same : P625L1648S3O0.box = b := Option.some.inj (sourceP625L1648S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1648S3O0 p w inside
  · subst k
    have same : P625L1649S0O0.box = b := Option.some.inj (sourceP625L1649S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1649S0O0 p w inside
  · subst k
    have same : P625L1649S2O0.box = b := Option.some.inj (sourceP625L1649S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1649S2O0 p w inside
  · subst k
    have same : P625L1649S3O0.box = b := Option.some.inj (sourceP625L1649S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1649S3O0 p w inside
  · subst k
    have same : P625L1649S4O0.box = b := Option.some.inj (sourceP625L1649S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1649S4O0 p w inside
  · subst k
    have same : P625L1649S5O0.box = b := Option.some.inj (sourceP625L1649S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1649S5O0 p w inside
  · subst k
    have same : P625L1649S6O0.box = b := Option.some.inj (sourceP625L1649S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0005.rowP625L1649S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0005
