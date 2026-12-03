import Cloud.Route.Crop.AppliedLinksPart0002Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((2,935,3,0),P2L935S3O0.box),((2,935,4,0),P2L935S4O0.box),((2,935,6,0),P2L935S6O0.box),((2,935,7,0),P2L935S7O0.box),((2,935,8,0),P2L935S8O0.box),((2,935,9,0),P2L935S9O0.box),((2,935,10,0),P2L935S10O0.box),((2,935,12,0),P2L935S12O0.box),((2,938,0,0),P2L938S0O0.box),((2,938,1,0),P2L938S1O0.box),((2,950,0,0),P2L950S0O0.box),((2,950,1,0),P2L950S1O0.box),((2,950,2,0),P2L950S2O0.box),((2,950,3,0),P2L950S3O0.box),((2,950,4,0),P2L950S4O0.box),((2,950,5,0),P2L950S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP2L935S3O0 : source (2,935,3,0) = some P2L935S3O0.box := by decide +kernel
theorem sourceP2L935S4O0 : source (2,935,4,0) = some P2L935S4O0.box := by decide +kernel
theorem sourceP2L935S6O0 : source (2,935,6,0) = some P2L935S6O0.box := by decide +kernel
theorem sourceP2L935S7O0 : source (2,935,7,0) = some P2L935S7O0.box := by decide +kernel
theorem sourceP2L935S8O0 : source (2,935,8,0) = some P2L935S8O0.box := by decide +kernel
theorem sourceP2L935S9O0 : source (2,935,9,0) = some P2L935S9O0.box := by decide +kernel
theorem sourceP2L935S10O0 : source (2,935,10,0) = some P2L935S10O0.box := by decide +kernel
theorem sourceP2L935S12O0 : source (2,935,12,0) = some P2L935S12O0.box := by decide +kernel
theorem sourceP2L938S0O0 : source (2,938,0,0) = some P2L938S0O0.box := by decide +kernel
theorem sourceP2L938S1O0 : source (2,938,1,0) = some P2L938S1O0.box := by decide +kernel
theorem sourceP2L950S0O0 : source (2,950,0,0) = some P2L950S0O0.box := by decide +kernel
theorem sourceP2L950S1O0 : source (2,950,1,0) = some P2L950S1O0.box := by decide +kernel
theorem sourceP2L950S2O0 : source (2,950,2,0) = some P2L950S2O0.box := by decide +kernel
theorem sourceP2L950S3O0 : source (2,950,3,0) = some P2L950S3O0.box := by decide +kernel
theorem sourceP2L950S4O0 : source (2,950,4,0) = some P2L950S4O0.box := by decide +kernel
theorem sourceP2L950S5O0 : source (2,950,5,0) = some P2L950S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (2,935,3,0) ∨ k = (2,935,4,0) ∨ k = (2,935,6,0) ∨ k = (2,935,7,0) ∨ k = (2,935,8,0) ∨ k = (2,935,9,0) ∨ k = (2,935,10,0) ∨ k = (2,935,12,0) ∨ k = (2,938,0,0) ∨ k = (2,938,1,0) ∨ k = (2,950,0,0) ∨ k = (2,950,1,0) ∨ k = (2,950,2,0) ∨ k = (2,950,3,0) ∨ k = (2,950,4,0) ∨ k = (2,950,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0002.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P2L935S3O0.box = b := Option.some.inj (sourceP2L935S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L935S3O0 p w inside
  · subst k
    have same : P2L935S4O0.box = b := Option.some.inj (sourceP2L935S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L935S4O0 p w inside
  · subst k
    have same : P2L935S6O0.box = b := Option.some.inj (sourceP2L935S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L935S6O0 p w inside
  · subst k
    have same : P2L935S7O0.box = b := Option.some.inj (sourceP2L935S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L935S7O0 p w inside
  · subst k
    have same : P2L935S8O0.box = b := Option.some.inj (sourceP2L935S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L935S8O0 p w inside
  · subst k
    have same : P2L935S9O0.box = b := Option.some.inj (sourceP2L935S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L935S9O0 p w inside
  · subst k
    have same : P2L935S10O0.box = b := Option.some.inj (sourceP2L935S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L935S10O0 p w inside
  · subst k
    have same : P2L935S12O0.box = b := Option.some.inj (sourceP2L935S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L935S12O0 p w inside
  · subst k
    have same : P2L938S0O0.box = b := Option.some.inj (sourceP2L938S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L938S0O0 p w inside
  · subst k
    have same : P2L938S1O0.box = b := Option.some.inj (sourceP2L938S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L938S1O0 p w inside
  · subst k
    have same : P2L950S0O0.box = b := Option.some.inj (sourceP2L950S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L950S0O0 p w inside
  · subst k
    have same : P2L950S1O0.box = b := Option.some.inj (sourceP2L950S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L950S1O0 p w inside
  · subst k
    have same : P2L950S2O0.box = b := Option.some.inj (sourceP2L950S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L950S2O0 p w inside
  · subst k
    have same : P2L950S3O0.box = b := Option.some.inj (sourceP2L950S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L950S3O0 p w inside
  · subst k
    have same : P2L950S4O0.box = b := Option.some.inj (sourceP2L950S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L950S4O0 p w inside
  · subst k
    have same : P2L950S5O0.box = b := Option.some.inj (sourceP2L950S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0004.rowP2L950S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0004
