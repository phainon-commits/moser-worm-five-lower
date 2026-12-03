import Cloud.Route.Crop.AppliedLinksPart0593Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,84,0,0),P593L84S0O0.box),((593,84,1,0),P593L84S1O0.box),((593,84,2,0),P593L84S2O0.box),((593,84,3,0),P593L84S3O0.box),((593,93,6,0),P593L93S6O0.box),((593,137,1,0),P593L137S1O0.box),((593,285,0,0),P593L285S0O0.box),((593,298,5,0),P593L298S5O0.box),((593,298,6,0),P593L298S6O0.box),((593,302,5,0),P593L302S5O0.box),((593,356,3,0),P593L356S3O0.box),((593,364,0,0),P593L364S0O0.box),((593,384,5,0),P593L384S5O0.box),((593,384,6,0),P593L384S6O0.box),((593,433,0,0),P593L433S0O0.box),((593,484,1,0),P593L484S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L84S0O0 : source (593,84,0,0) = some P593L84S0O0.box := by decide +kernel
theorem sourceP593L84S1O0 : source (593,84,1,0) = some P593L84S1O0.box := by decide +kernel
theorem sourceP593L84S2O0 : source (593,84,2,0) = some P593L84S2O0.box := by decide +kernel
theorem sourceP593L84S3O0 : source (593,84,3,0) = some P593L84S3O0.box := by decide +kernel
theorem sourceP593L93S6O0 : source (593,93,6,0) = some P593L93S6O0.box := by decide +kernel
theorem sourceP593L137S1O0 : source (593,137,1,0) = some P593L137S1O0.box := by decide +kernel
theorem sourceP593L285S0O0 : source (593,285,0,0) = some P593L285S0O0.box := by decide +kernel
theorem sourceP593L298S5O0 : source (593,298,5,0) = some P593L298S5O0.box := by decide +kernel
theorem sourceP593L298S6O0 : source (593,298,6,0) = some P593L298S6O0.box := by decide +kernel
theorem sourceP593L302S5O0 : source (593,302,5,0) = some P593L302S5O0.box := by decide +kernel
theorem sourceP593L356S3O0 : source (593,356,3,0) = some P593L356S3O0.box := by decide +kernel
theorem sourceP593L364S0O0 : source (593,364,0,0) = some P593L364S0O0.box := by decide +kernel
theorem sourceP593L384S5O0 : source (593,384,5,0) = some P593L384S5O0.box := by decide +kernel
theorem sourceP593L384S6O0 : source (593,384,6,0) = some P593L384S6O0.box := by decide +kernel
theorem sourceP593L433S0O0 : source (593,433,0,0) = some P593L433S0O0.box := by decide +kernel
theorem sourceP593L484S1O0 : source (593,484,1,0) = some P593L484S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,84,0,0) ∨ k = (593,84,1,0) ∨ k = (593,84,2,0) ∨ k = (593,84,3,0) ∨ k = (593,93,6,0) ∨ k = (593,137,1,0) ∨ k = (593,285,0,0) ∨ k = (593,298,5,0) ∨ k = (593,298,6,0) ∨ k = (593,302,5,0) ∨ k = (593,356,3,0) ∨ k = (593,364,0,0) ∨ k = (593,384,5,0) ∨ k = (593,384,6,0) ∨ k = (593,433,0,0) ∨ k = (593,484,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P593L84S0O0.box = b := Option.some.inj (sourceP593L84S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L84S0O0 p w inside
  · subst k
    have same : P593L84S1O0.box = b := Option.some.inj (sourceP593L84S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L84S1O0 p w inside
  · subst k
    have same : P593L84S2O0.box = b := Option.some.inj (sourceP593L84S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L84S2O0 p w inside
  · subst k
    have same : P593L84S3O0.box = b := Option.some.inj (sourceP593L84S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L84S3O0 p w inside
  · subst k
    have same : P593L93S6O0.box = b := Option.some.inj (sourceP593L93S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L93S6O0 p w inside
  · subst k
    have same : P593L137S1O0.box = b := Option.some.inj (sourceP593L137S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L137S1O0 p w inside
  · subst k
    have same : P593L285S0O0.box = b := Option.some.inj (sourceP593L285S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L285S0O0 p w inside
  · subst k
    have same : P593L298S5O0.box = b := Option.some.inj (sourceP593L298S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L298S5O0 p w inside
  · subst k
    have same : P593L298S6O0.box = b := Option.some.inj (sourceP593L298S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L298S6O0 p w inside
  · subst k
    have same : P593L302S5O0.box = b := Option.some.inj (sourceP593L302S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L302S5O0 p w inside
  · subst k
    have same : P593L356S3O0.box = b := Option.some.inj (sourceP593L356S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L356S3O0 p w inside
  · subst k
    have same : P593L364S0O0.box = b := Option.some.inj (sourceP593L364S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L364S0O0 p w inside
  · subst k
    have same : P593L384S5O0.box = b := Option.some.inj (sourceP593L384S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L384S5O0 p w inside
  · subst k
    have same : P593L384S6O0.box = b := Option.some.inj (sourceP593L384S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L384S6O0 p w inside
  · subst k
    have same : P593L433S0O0.box = b := Option.some.inj (sourceP593L433S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L433S0O0 p w inside
  · subst k
    have same : P593L484S1O0.box = b := Option.some.inj (sourceP593L484S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0000.rowP593L484S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0000
