import Cloud.Route.Crop.AppliedLinksPart0002Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((2,1007,1,0),P2L1007S1O0.box),((2,1007,3,0),P2L1007S3O0.box),((2,1025,0,0),P2L1025S0O0.box),((2,1025,1,0),P2L1025S1O0.box),((2,1025,2,0),P2L1025S2O0.box),((2,1025,4,0),P2L1025S4O0.box),((2,1025,5,0),P2L1025S5O0.box),((2,1025,6,0),P2L1025S6O0.box),((2,1031,0,0),P2L1031S0O0.box),((2,1031,2,0),P2L1031S2O0.box),((2,1031,3,0),P2L1031S3O0.box),((2,1031,4,0),P2L1031S4O0.box),((2,1740,0,0),P2L1740S0O0.box),((2,1740,1,0),P2L1740S1O0.box),((2,1740,2,0),P2L1740S2O0.box),((2,1740,4,0),P2L1740S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP2L1007S1O0 : source (2,1007,1,0) = some P2L1007S1O0.box := by decide +kernel
theorem sourceP2L1007S3O0 : source (2,1007,3,0) = some P2L1007S3O0.box := by decide +kernel
theorem sourceP2L1025S0O0 : source (2,1025,0,0) = some P2L1025S0O0.box := by decide +kernel
theorem sourceP2L1025S1O0 : source (2,1025,1,0) = some P2L1025S1O0.box := by decide +kernel
theorem sourceP2L1025S2O0 : source (2,1025,2,0) = some P2L1025S2O0.box := by decide +kernel
theorem sourceP2L1025S4O0 : source (2,1025,4,0) = some P2L1025S4O0.box := by decide +kernel
theorem sourceP2L1025S5O0 : source (2,1025,5,0) = some P2L1025S5O0.box := by decide +kernel
theorem sourceP2L1025S6O0 : source (2,1025,6,0) = some P2L1025S6O0.box := by decide +kernel
theorem sourceP2L1031S0O0 : source (2,1031,0,0) = some P2L1031S0O0.box := by decide +kernel
theorem sourceP2L1031S2O0 : source (2,1031,2,0) = some P2L1031S2O0.box := by decide +kernel
theorem sourceP2L1031S3O0 : source (2,1031,3,0) = some P2L1031S3O0.box := by decide +kernel
theorem sourceP2L1031S4O0 : source (2,1031,4,0) = some P2L1031S4O0.box := by decide +kernel
theorem sourceP2L1740S0O0 : source (2,1740,0,0) = some P2L1740S0O0.box := by decide +kernel
theorem sourceP2L1740S1O0 : source (2,1740,1,0) = some P2L1740S1O0.box := by decide +kernel
theorem sourceP2L1740S2O0 : source (2,1740,2,0) = some P2L1740S2O0.box := by decide +kernel
theorem sourceP2L1740S4O0 : source (2,1740,4,0) = some P2L1740S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (2,1007,1,0) ∨ k = (2,1007,3,0) ∨ k = (2,1025,0,0) ∨ k = (2,1025,1,0) ∨ k = (2,1025,2,0) ∨ k = (2,1025,4,0) ∨ k = (2,1025,5,0) ∨ k = (2,1025,6,0) ∨ k = (2,1031,0,0) ∨ k = (2,1031,2,0) ∨ k = (2,1031,3,0) ∨ k = (2,1031,4,0) ∨ k = (2,1740,0,0) ∨ k = (2,1740,1,0) ∨ k = (2,1740,2,0) ∨ k = (2,1740,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0002.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P2L1007S1O0.box = b := Option.some.inj (sourceP2L1007S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1007S1O0 p w inside
  · subst k
    have same : P2L1007S3O0.box = b := Option.some.inj (sourceP2L1007S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1007S3O0 p w inside
  · subst k
    have same : P2L1025S0O0.box = b := Option.some.inj (sourceP2L1025S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1025S0O0 p w inside
  · subst k
    have same : P2L1025S1O0.box = b := Option.some.inj (sourceP2L1025S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1025S1O0 p w inside
  · subst k
    have same : P2L1025S2O0.box = b := Option.some.inj (sourceP2L1025S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1025S2O0 p w inside
  · subst k
    have same : P2L1025S4O0.box = b := Option.some.inj (sourceP2L1025S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1025S4O0 p w inside
  · subst k
    have same : P2L1025S5O0.box = b := Option.some.inj (sourceP2L1025S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1025S5O0 p w inside
  · subst k
    have same : P2L1025S6O0.box = b := Option.some.inj (sourceP2L1025S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1025S6O0 p w inside
  · subst k
    have same : P2L1031S0O0.box = b := Option.some.inj (sourceP2L1031S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1031S0O0 p w inside
  · subst k
    have same : P2L1031S2O0.box = b := Option.some.inj (sourceP2L1031S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1031S2O0 p w inside
  · subst k
    have same : P2L1031S3O0.box = b := Option.some.inj (sourceP2L1031S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1031S3O0 p w inside
  · subst k
    have same : P2L1031S4O0.box = b := Option.some.inj (sourceP2L1031S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1031S4O0 p w inside
  · subst k
    have same : P2L1740S0O0.box = b := Option.some.inj (sourceP2L1740S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1740S0O0 p w inside
  · subst k
    have same : P2L1740S1O0.box = b := Option.some.inj (sourceP2L1740S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1740S1O0 p w inside
  · subst k
    have same : P2L1740S2O0.box = b := Option.some.inj (sourceP2L1740S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1740S2O0 p w inside
  · subst k
    have same : P2L1740S4O0.box = b := Option.some.inj (sourceP2L1740S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0007.rowP2L1740S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0007
