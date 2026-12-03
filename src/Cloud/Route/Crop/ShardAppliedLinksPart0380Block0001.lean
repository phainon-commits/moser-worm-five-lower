import Cloud.Route.Crop.AppliedLinksPart0380Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((380,173,5,0),P380L173S5O0.box),((380,173,6,0),P380L173S6O0.box),((380,173,7,0),P380L173S7O0.box),((380,174,1,0),P380L174S1O0.box),((380,174,2,0),P380L174S2O0.box),((380,174,5,0),P380L174S5O0.box),((380,195,0,0),P380L195S0O0.box),((380,195,1,0),P380L195S1O0.box),((380,195,6,0),P380L195S6O0.box),((380,196,0,0),P380L196S0O0.box),((380,196,1,0),P380L196S1O0.box),((380,196,2,0),P380L196S2O0.box),((380,196,3,0),P380L196S3O0.box),((380,196,5,0),P380L196S5O0.box),((380,196,7,0),P380L196S7O0.box),((380,202,0,0),P380L202S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP380L173S5O0 : source (380,173,5,0) = some P380L173S5O0.box := by decide +kernel
theorem sourceP380L173S6O0 : source (380,173,6,0) = some P380L173S6O0.box := by decide +kernel
theorem sourceP380L173S7O0 : source (380,173,7,0) = some P380L173S7O0.box := by decide +kernel
theorem sourceP380L174S1O0 : source (380,174,1,0) = some P380L174S1O0.box := by decide +kernel
theorem sourceP380L174S2O0 : source (380,174,2,0) = some P380L174S2O0.box := by decide +kernel
theorem sourceP380L174S5O0 : source (380,174,5,0) = some P380L174S5O0.box := by decide +kernel
theorem sourceP380L195S0O0 : source (380,195,0,0) = some P380L195S0O0.box := by decide +kernel
theorem sourceP380L195S1O0 : source (380,195,1,0) = some P380L195S1O0.box := by decide +kernel
theorem sourceP380L195S6O0 : source (380,195,6,0) = some P380L195S6O0.box := by decide +kernel
theorem sourceP380L196S0O0 : source (380,196,0,0) = some P380L196S0O0.box := by decide +kernel
theorem sourceP380L196S1O0 : source (380,196,1,0) = some P380L196S1O0.box := by decide +kernel
theorem sourceP380L196S2O0 : source (380,196,2,0) = some P380L196S2O0.box := by decide +kernel
theorem sourceP380L196S3O0 : source (380,196,3,0) = some P380L196S3O0.box := by decide +kernel
theorem sourceP380L196S5O0 : source (380,196,5,0) = some P380L196S5O0.box := by decide +kernel
theorem sourceP380L196S7O0 : source (380,196,7,0) = some P380L196S7O0.box := by decide +kernel
theorem sourceP380L202S0O0 : source (380,202,0,0) = some P380L202S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (380,173,5,0) ∨ k = (380,173,6,0) ∨ k = (380,173,7,0) ∨ k = (380,174,1,0) ∨ k = (380,174,2,0) ∨ k = (380,174,5,0) ∨ k = (380,195,0,0) ∨ k = (380,195,1,0) ∨ k = (380,195,6,0) ∨ k = (380,196,0,0) ∨ k = (380,196,1,0) ∨ k = (380,196,2,0) ∨ k = (380,196,3,0) ∨ k = (380,196,5,0) ∨ k = (380,196,7,0) ∨ k = (380,202,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0380.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P380L173S5O0.box = b := Option.some.inj (sourceP380L173S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L173S5O0 p w inside
  · subst k
    have same : P380L173S6O0.box = b := Option.some.inj (sourceP380L173S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L173S6O0 p w inside
  · subst k
    have same : P380L173S7O0.box = b := Option.some.inj (sourceP380L173S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L173S7O0 p w inside
  · subst k
    have same : P380L174S1O0.box = b := Option.some.inj (sourceP380L174S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L174S1O0 p w inside
  · subst k
    have same : P380L174S2O0.box = b := Option.some.inj (sourceP380L174S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L174S2O0 p w inside
  · subst k
    have same : P380L174S5O0.box = b := Option.some.inj (sourceP380L174S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L174S5O0 p w inside
  · subst k
    have same : P380L195S0O0.box = b := Option.some.inj (sourceP380L195S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L195S0O0 p w inside
  · subst k
    have same : P380L195S1O0.box = b := Option.some.inj (sourceP380L195S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L195S1O0 p w inside
  · subst k
    have same : P380L195S6O0.box = b := Option.some.inj (sourceP380L195S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L195S6O0 p w inside
  · subst k
    have same : P380L196S0O0.box = b := Option.some.inj (sourceP380L196S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L196S0O0 p w inside
  · subst k
    have same : P380L196S1O0.box = b := Option.some.inj (sourceP380L196S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L196S1O0 p w inside
  · subst k
    have same : P380L196S2O0.box = b := Option.some.inj (sourceP380L196S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L196S2O0 p w inside
  · subst k
    have same : P380L196S3O0.box = b := Option.some.inj (sourceP380L196S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L196S3O0 p w inside
  · subst k
    have same : P380L196S5O0.box = b := Option.some.inj (sourceP380L196S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L196S5O0 p w inside
  · subst k
    have same : P380L196S7O0.box = b := Option.some.inj (sourceP380L196S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L196S7O0 p w inside
  · subst k
    have same : P380L202S0O0.box = b := Option.some.inj (sourceP380L202S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0001.rowP380L202S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0001
