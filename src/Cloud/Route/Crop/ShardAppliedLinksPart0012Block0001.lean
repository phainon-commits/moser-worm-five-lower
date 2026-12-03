import Cloud.Route.Crop.AppliedLinksPart0012Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0012Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((12,633,2,0),P12L633S2O0.box),((12,633,4,0),P12L633S4O0.box),((12,633,5,0),P12L633S5O0.box),((12,633,6,0),P12L633S6O0.box),((12,633,7,0),P12L633S7O0.box),((12,633,9,0),P12L633S9O0.box),((12,633,15,0),P12L633S15O0.box),((12,739,0,0),P12L739S0O0.box),((12,739,1,0),P12L739S1O0.box),((12,739,2,0),P12L739S2O0.box),((12,739,3,0),P12L739S3O0.box),((12,739,4,0),P12L739S4O0.box),((12,739,5,0),P12L739S5O0.box),((12,739,6,0),P12L739S6O0.box),((12,739,7,0),P12L739S7O0.box),((12,739,8,0),P12L739S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP12L633S2O0 : source (12,633,2,0) = some P12L633S2O0.box := by decide +kernel
theorem sourceP12L633S4O0 : source (12,633,4,0) = some P12L633S4O0.box := by decide +kernel
theorem sourceP12L633S5O0 : source (12,633,5,0) = some P12L633S5O0.box := by decide +kernel
theorem sourceP12L633S6O0 : source (12,633,6,0) = some P12L633S6O0.box := by decide +kernel
theorem sourceP12L633S7O0 : source (12,633,7,0) = some P12L633S7O0.box := by decide +kernel
theorem sourceP12L633S9O0 : source (12,633,9,0) = some P12L633S9O0.box := by decide +kernel
theorem sourceP12L633S15O0 : source (12,633,15,0) = some P12L633S15O0.box := by decide +kernel
theorem sourceP12L739S0O0 : source (12,739,0,0) = some P12L739S0O0.box := by decide +kernel
theorem sourceP12L739S1O0 : source (12,739,1,0) = some P12L739S1O0.box := by decide +kernel
theorem sourceP12L739S2O0 : source (12,739,2,0) = some P12L739S2O0.box := by decide +kernel
theorem sourceP12L739S3O0 : source (12,739,3,0) = some P12L739S3O0.box := by decide +kernel
theorem sourceP12L739S4O0 : source (12,739,4,0) = some P12L739S4O0.box := by decide +kernel
theorem sourceP12L739S5O0 : source (12,739,5,0) = some P12L739S5O0.box := by decide +kernel
theorem sourceP12L739S6O0 : source (12,739,6,0) = some P12L739S6O0.box := by decide +kernel
theorem sourceP12L739S7O0 : source (12,739,7,0) = some P12L739S7O0.box := by decide +kernel
theorem sourceP12L739S8O0 : source (12,739,8,0) = some P12L739S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (12,633,2,0) ∨ k = (12,633,4,0) ∨ k = (12,633,5,0) ∨ k = (12,633,6,0) ∨ k = (12,633,7,0) ∨ k = (12,633,9,0) ∨ k = (12,633,15,0) ∨ k = (12,739,0,0) ∨ k = (12,739,1,0) ∨ k = (12,739,2,0) ∨ k = (12,739,3,0) ∨ k = (12,739,4,0) ∨ k = (12,739,5,0) ∨ k = (12,739,6,0) ∨ k = (12,739,7,0) ∨ k = (12,739,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0012.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P12L633S2O0.box = b := Option.some.inj (sourceP12L633S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L633S2O0 p w inside
  · subst k
    have same : P12L633S4O0.box = b := Option.some.inj (sourceP12L633S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L633S4O0 p w inside
  · subst k
    have same : P12L633S5O0.box = b := Option.some.inj (sourceP12L633S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L633S5O0 p w inside
  · subst k
    have same : P12L633S6O0.box = b := Option.some.inj (sourceP12L633S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L633S6O0 p w inside
  · subst k
    have same : P12L633S7O0.box = b := Option.some.inj (sourceP12L633S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L633S7O0 p w inside
  · subst k
    have same : P12L633S9O0.box = b := Option.some.inj (sourceP12L633S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L633S9O0 p w inside
  · subst k
    have same : P12L633S15O0.box = b := Option.some.inj (sourceP12L633S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L633S15O0 p w inside
  · subst k
    have same : P12L739S0O0.box = b := Option.some.inj (sourceP12L739S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L739S0O0 p w inside
  · subst k
    have same : P12L739S1O0.box = b := Option.some.inj (sourceP12L739S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L739S1O0 p w inside
  · subst k
    have same : P12L739S2O0.box = b := Option.some.inj (sourceP12L739S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L739S2O0 p w inside
  · subst k
    have same : P12L739S3O0.box = b := Option.some.inj (sourceP12L739S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L739S3O0 p w inside
  · subst k
    have same : P12L739S4O0.box = b := Option.some.inj (sourceP12L739S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L739S4O0 p w inside
  · subst k
    have same : P12L739S5O0.box = b := Option.some.inj (sourceP12L739S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L739S5O0 p w inside
  · subst k
    have same : P12L739S6O0.box = b := Option.some.inj (sourceP12L739S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L739S6O0 p w inside
  · subst k
    have same : P12L739S7O0.box = b := Option.some.inj (sourceP12L739S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L739S7O0 p w inside
  · subst k
    have same : P12L739S8O0.box = b := Option.some.inj (sourceP12L739S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0001.rowP12L739S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0012Block0001
