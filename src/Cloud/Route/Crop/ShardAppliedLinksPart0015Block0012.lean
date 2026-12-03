import Cloud.Route.Crop.AppliedLinksPart0015Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,4511,1,0),P15L4511S1O0.box),((15,4511,2,0),P15L4511S2O0.box),((15,4511,3,0),P15L4511S3O0.box),((15,4520,0,0),P15L4520S0O0.box),((15,4520,2,0),P15L4520S2O0.box),((15,4520,3,0),P15L4520S3O0.box),((15,4520,4,0),P15L4520S4O0.box),((15,4520,5,0),P15L4520S5O0.box),((15,4520,6,0),P15L4520S6O0.box),((15,4520,8,0),P15L4520S8O0.box),((15,4520,9,0),P15L4520S9O0.box),((15,4534,1,0),P15L4534S1O0.box),((15,4534,2,0),P15L4534S2O0.box),((15,4534,3,0),P15L4534S3O0.box),((15,4534,4,0),P15L4534S4O0.box),((15,4534,5,0),P15L4534S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L4511S1O0 : source (15,4511,1,0) = some P15L4511S1O0.box := by decide +kernel
theorem sourceP15L4511S2O0 : source (15,4511,2,0) = some P15L4511S2O0.box := by decide +kernel
theorem sourceP15L4511S3O0 : source (15,4511,3,0) = some P15L4511S3O0.box := by decide +kernel
theorem sourceP15L4520S0O0 : source (15,4520,0,0) = some P15L4520S0O0.box := by decide +kernel
theorem sourceP15L4520S2O0 : source (15,4520,2,0) = some P15L4520S2O0.box := by decide +kernel
theorem sourceP15L4520S3O0 : source (15,4520,3,0) = some P15L4520S3O0.box := by decide +kernel
theorem sourceP15L4520S4O0 : source (15,4520,4,0) = some P15L4520S4O0.box := by decide +kernel
theorem sourceP15L4520S5O0 : source (15,4520,5,0) = some P15L4520S5O0.box := by decide +kernel
theorem sourceP15L4520S6O0 : source (15,4520,6,0) = some P15L4520S6O0.box := by decide +kernel
theorem sourceP15L4520S8O0 : source (15,4520,8,0) = some P15L4520S8O0.box := by decide +kernel
theorem sourceP15L4520S9O0 : source (15,4520,9,0) = some P15L4520S9O0.box := by decide +kernel
theorem sourceP15L4534S1O0 : source (15,4534,1,0) = some P15L4534S1O0.box := by decide +kernel
theorem sourceP15L4534S2O0 : source (15,4534,2,0) = some P15L4534S2O0.box := by decide +kernel
theorem sourceP15L4534S3O0 : source (15,4534,3,0) = some P15L4534S3O0.box := by decide +kernel
theorem sourceP15L4534S4O0 : source (15,4534,4,0) = some P15L4534S4O0.box := by decide +kernel
theorem sourceP15L4534S5O0 : source (15,4534,5,0) = some P15L4534S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,4511,1,0) ∨ k = (15,4511,2,0) ∨ k = (15,4511,3,0) ∨ k = (15,4520,0,0) ∨ k = (15,4520,2,0) ∨ k = (15,4520,3,0) ∨ k = (15,4520,4,0) ∨ k = (15,4520,5,0) ∨ k = (15,4520,6,0) ∨ k = (15,4520,8,0) ∨ k = (15,4520,9,0) ∨ k = (15,4534,1,0) ∨ k = (15,4534,2,0) ∨ k = (15,4534,3,0) ∨ k = (15,4534,4,0) ∨ k = (15,4534,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L4511S1O0.box = b := Option.some.inj (sourceP15L4511S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4511S1O0 p w inside
  · subst k
    have same : P15L4511S2O0.box = b := Option.some.inj (sourceP15L4511S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4511S2O0 p w inside
  · subst k
    have same : P15L4511S3O0.box = b := Option.some.inj (sourceP15L4511S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4511S3O0 p w inside
  · subst k
    have same : P15L4520S0O0.box = b := Option.some.inj (sourceP15L4520S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4520S0O0 p w inside
  · subst k
    have same : P15L4520S2O0.box = b := Option.some.inj (sourceP15L4520S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4520S2O0 p w inside
  · subst k
    have same : P15L4520S3O0.box = b := Option.some.inj (sourceP15L4520S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4520S3O0 p w inside
  · subst k
    have same : P15L4520S4O0.box = b := Option.some.inj (sourceP15L4520S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4520S4O0 p w inside
  · subst k
    have same : P15L4520S5O0.box = b := Option.some.inj (sourceP15L4520S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4520S5O0 p w inside
  · subst k
    have same : P15L4520S6O0.box = b := Option.some.inj (sourceP15L4520S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4520S6O0 p w inside
  · subst k
    have same : P15L4520S8O0.box = b := Option.some.inj (sourceP15L4520S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4520S8O0 p w inside
  · subst k
    have same : P15L4520S9O0.box = b := Option.some.inj (sourceP15L4520S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4520S9O0 p w inside
  · subst k
    have same : P15L4534S1O0.box = b := Option.some.inj (sourceP15L4534S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4534S1O0 p w inside
  · subst k
    have same : P15L4534S2O0.box = b := Option.some.inj (sourceP15L4534S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4534S2O0 p w inside
  · subst k
    have same : P15L4534S3O0.box = b := Option.some.inj (sourceP15L4534S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4534S3O0 p w inside
  · subst k
    have same : P15L4534S4O0.box = b := Option.some.inj (sourceP15L4534S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4534S4O0 p w inside
  · subst k
    have same : P15L4534S5O0.box = b := Option.some.inj (sourceP15L4534S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0012.rowP15L4534S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0012
