import Cloud.Route.Crop.AppliedLinksPart0369Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,126,0,0),P369L126S0O0.box),((369,132,10,0),P369L132S10O0.box),((369,132,13,0),P369L132S13O0.box),((369,171,0,0),P369L171S0O0.box),((369,171,1,0),P369L171S1O0.box),((369,174,9,0),P369L174S9O0.box),((369,196,4,0),P369L196S4O0.box),((369,196,8,0),P369L196S8O0.box),((369,241,0,0),P369L241S0O0.box),((369,243,0,0),P369L243S0O0.box),((369,243,1,0),P369L243S1O0.box),((369,243,2,0),P369L243S2O0.box),((369,243,3,0),P369L243S3O0.box),((369,243,5,0),P369L243S5O0.box),((369,245,0,0),P369L245S0O0.box),((369,318,1,0),P369L318S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L126S0O0 : source (369,126,0,0) = some P369L126S0O0.box := by decide +kernel
theorem sourceP369L132S10O0 : source (369,132,10,0) = some P369L132S10O0.box := by decide +kernel
theorem sourceP369L132S13O0 : source (369,132,13,0) = some P369L132S13O0.box := by decide +kernel
theorem sourceP369L171S0O0 : source (369,171,0,0) = some P369L171S0O0.box := by decide +kernel
theorem sourceP369L171S1O0 : source (369,171,1,0) = some P369L171S1O0.box := by decide +kernel
theorem sourceP369L174S9O0 : source (369,174,9,0) = some P369L174S9O0.box := by decide +kernel
theorem sourceP369L196S4O0 : source (369,196,4,0) = some P369L196S4O0.box := by decide +kernel
theorem sourceP369L196S8O0 : source (369,196,8,0) = some P369L196S8O0.box := by decide +kernel
theorem sourceP369L241S0O0 : source (369,241,0,0) = some P369L241S0O0.box := by decide +kernel
theorem sourceP369L243S0O0 : source (369,243,0,0) = some P369L243S0O0.box := by decide +kernel
theorem sourceP369L243S1O0 : source (369,243,1,0) = some P369L243S1O0.box := by decide +kernel
theorem sourceP369L243S2O0 : source (369,243,2,0) = some P369L243S2O0.box := by decide +kernel
theorem sourceP369L243S3O0 : source (369,243,3,0) = some P369L243S3O0.box := by decide +kernel
theorem sourceP369L243S5O0 : source (369,243,5,0) = some P369L243S5O0.box := by decide +kernel
theorem sourceP369L245S0O0 : source (369,245,0,0) = some P369L245S0O0.box := by decide +kernel
theorem sourceP369L318S1O0 : source (369,318,1,0) = some P369L318S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,126,0,0) ∨ k = (369,132,10,0) ∨ k = (369,132,13,0) ∨ k = (369,171,0,0) ∨ k = (369,171,1,0) ∨ k = (369,174,9,0) ∨ k = (369,196,4,0) ∨ k = (369,196,8,0) ∨ k = (369,241,0,0) ∨ k = (369,243,0,0) ∨ k = (369,243,1,0) ∨ k = (369,243,2,0) ∨ k = (369,243,3,0) ∨ k = (369,243,5,0) ∨ k = (369,245,0,0) ∨ k = (369,318,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L126S0O0.box = b := Option.some.inj (sourceP369L126S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L126S0O0 p w inside
  · subst k
    have same : P369L132S10O0.box = b := Option.some.inj (sourceP369L132S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L132S10O0 p w inside
  · subst k
    have same : P369L132S13O0.box = b := Option.some.inj (sourceP369L132S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L132S13O0 p w inside
  · subst k
    have same : P369L171S0O0.box = b := Option.some.inj (sourceP369L171S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L171S0O0 p w inside
  · subst k
    have same : P369L171S1O0.box = b := Option.some.inj (sourceP369L171S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L171S1O0 p w inside
  · subst k
    have same : P369L174S9O0.box = b := Option.some.inj (sourceP369L174S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L174S9O0 p w inside
  · subst k
    have same : P369L196S4O0.box = b := Option.some.inj (sourceP369L196S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L196S4O0 p w inside
  · subst k
    have same : P369L196S8O0.box = b := Option.some.inj (sourceP369L196S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L196S8O0 p w inside
  · subst k
    have same : P369L241S0O0.box = b := Option.some.inj (sourceP369L241S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L241S0O0 p w inside
  · subst k
    have same : P369L243S0O0.box = b := Option.some.inj (sourceP369L243S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L243S0O0 p w inside
  · subst k
    have same : P369L243S1O0.box = b := Option.some.inj (sourceP369L243S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L243S1O0 p w inside
  · subst k
    have same : P369L243S2O0.box = b := Option.some.inj (sourceP369L243S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L243S2O0 p w inside
  · subst k
    have same : P369L243S3O0.box = b := Option.some.inj (sourceP369L243S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L243S3O0 p w inside
  · subst k
    have same : P369L243S5O0.box = b := Option.some.inj (sourceP369L243S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L243S5O0 p w inside
  · subst k
    have same : P369L245S0O0.box = b := Option.some.inj (sourceP369L245S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L245S0O0 p w inside
  · subst k
    have same : P369L318S1O0.box = b := Option.some.inj (sourceP369L318S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0000.rowP369L318S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0000
