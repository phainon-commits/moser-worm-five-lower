import Cloud.Route.Crop.AppliedLinksPart0898Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,2867,7,0),P898L2867S7O0.box),((898,2920,1,0),P898L2920S1O0.box),((898,2920,2,0),P898L2920S2O0.box),((898,2934,1,0),P898L2934S1O0.box),((898,2934,2,0),P898L2934S2O0.box),((898,2934,3,0),P898L2934S3O0.box),((898,2961,0,0),P898L2961S0O0.box),((898,2961,1,0),P898L2961S1O0.box),((898,2961,3,0),P898L2961S3O0.box),((898,2961,4,0),P898L2961S4O0.box),((898,2969,0,0),P898L2969S0O0.box),((898,3029,0,0),P898L3029S0O0.box),((898,3087,2,0),P898L3087S2O0.box),((898,3170,1,0),P898L3170S1O0.box),((898,3170,2,0),P898L3170S2O0.box),((898,3170,3,0),P898L3170S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L2867S7O0 : source (898,2867,7,0) = some P898L2867S7O0.box := by decide +kernel
theorem sourceP898L2920S1O0 : source (898,2920,1,0) = some P898L2920S1O0.box := by decide +kernel
theorem sourceP898L2920S2O0 : source (898,2920,2,0) = some P898L2920S2O0.box := by decide +kernel
theorem sourceP898L2934S1O0 : source (898,2934,1,0) = some P898L2934S1O0.box := by decide +kernel
theorem sourceP898L2934S2O0 : source (898,2934,2,0) = some P898L2934S2O0.box := by decide +kernel
theorem sourceP898L2934S3O0 : source (898,2934,3,0) = some P898L2934S3O0.box := by decide +kernel
theorem sourceP898L2961S0O0 : source (898,2961,0,0) = some P898L2961S0O0.box := by decide +kernel
theorem sourceP898L2961S1O0 : source (898,2961,1,0) = some P898L2961S1O0.box := by decide +kernel
theorem sourceP898L2961S3O0 : source (898,2961,3,0) = some P898L2961S3O0.box := by decide +kernel
theorem sourceP898L2961S4O0 : source (898,2961,4,0) = some P898L2961S4O0.box := by decide +kernel
theorem sourceP898L2969S0O0 : source (898,2969,0,0) = some P898L2969S0O0.box := by decide +kernel
theorem sourceP898L3029S0O0 : source (898,3029,0,0) = some P898L3029S0O0.box := by decide +kernel
theorem sourceP898L3087S2O0 : source (898,3087,2,0) = some P898L3087S2O0.box := by decide +kernel
theorem sourceP898L3170S1O0 : source (898,3170,1,0) = some P898L3170S1O0.box := by decide +kernel
theorem sourceP898L3170S2O0 : source (898,3170,2,0) = some P898L3170S2O0.box := by decide +kernel
theorem sourceP898L3170S3O0 : source (898,3170,3,0) = some P898L3170S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,2867,7,0) ∨ k = (898,2920,1,0) ∨ k = (898,2920,2,0) ∨ k = (898,2934,1,0) ∨ k = (898,2934,2,0) ∨ k = (898,2934,3,0) ∨ k = (898,2961,0,0) ∨ k = (898,2961,1,0) ∨ k = (898,2961,3,0) ∨ k = (898,2961,4,0) ∨ k = (898,2969,0,0) ∨ k = (898,3029,0,0) ∨ k = (898,3087,2,0) ∨ k = (898,3170,1,0) ∨ k = (898,3170,2,0) ∨ k = (898,3170,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L2867S7O0.box = b := Option.some.inj (sourceP898L2867S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2867S7O0 p w inside
  · subst k
    have same : P898L2920S1O0.box = b := Option.some.inj (sourceP898L2920S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2920S1O0 p w inside
  · subst k
    have same : P898L2920S2O0.box = b := Option.some.inj (sourceP898L2920S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2920S2O0 p w inside
  · subst k
    have same : P898L2934S1O0.box = b := Option.some.inj (sourceP898L2934S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2934S1O0 p w inside
  · subst k
    have same : P898L2934S2O0.box = b := Option.some.inj (sourceP898L2934S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2934S2O0 p w inside
  · subst k
    have same : P898L2934S3O0.box = b := Option.some.inj (sourceP898L2934S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2934S3O0 p w inside
  · subst k
    have same : P898L2961S0O0.box = b := Option.some.inj (sourceP898L2961S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2961S0O0 p w inside
  · subst k
    have same : P898L2961S1O0.box = b := Option.some.inj (sourceP898L2961S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2961S1O0 p w inside
  · subst k
    have same : P898L2961S3O0.box = b := Option.some.inj (sourceP898L2961S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2961S3O0 p w inside
  · subst k
    have same : P898L2961S4O0.box = b := Option.some.inj (sourceP898L2961S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2961S4O0 p w inside
  · subst k
    have same : P898L2969S0O0.box = b := Option.some.inj (sourceP898L2969S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L2969S0O0 p w inside
  · subst k
    have same : P898L3029S0O0.box = b := Option.some.inj (sourceP898L3029S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L3029S0O0 p w inside
  · subst k
    have same : P898L3087S2O0.box = b := Option.some.inj (sourceP898L3087S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L3087S2O0 p w inside
  · subst k
    have same : P898L3170S1O0.box = b := Option.some.inj (sourceP898L3170S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L3170S1O0 p w inside
  · subst k
    have same : P898L3170S2O0.box = b := Option.some.inj (sourceP898L3170S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L3170S2O0 p w inside
  · subst k
    have same : P898L3170S3O0.box = b := Option.some.inj (sourceP898L3170S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0014.rowP898L3170S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0014
