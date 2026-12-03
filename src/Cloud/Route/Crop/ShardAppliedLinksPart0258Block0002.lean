import Cloud.Route.Crop.AppliedLinksPart0258Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0258Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((258,1024,0,0),P258L1024S0O0.box),((258,1024,1,0),P258L1024S1O0.box),((258,1024,2,0),P258L1024S2O0.box),((258,1024,3,0),P258L1024S3O0.box),((258,1031,0,0),P258L1031S0O0.box),((258,1031,1,0),P258L1031S1O0.box),((258,1354,0,0),P258L1354S0O0.box),((258,1354,1,0),P258L1354S1O0.box),((258,1354,2,0),P258L1354S2O0.box),((258,1354,3,0),P258L1354S3O0.box),((258,1354,4,0),P258L1354S4O0.box),((258,1354,5,0),P258L1354S5O0.box),((258,1354,6,0),P258L1354S6O0.box),((258,1495,0,0),P258L1495S0O0.box),((258,1495,1,0),P258L1495S1O0.box),((258,1495,2,0),P258L1495S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP258L1024S0O0 : source (258,1024,0,0) = some P258L1024S0O0.box := by decide +kernel
theorem sourceP258L1024S1O0 : source (258,1024,1,0) = some P258L1024S1O0.box := by decide +kernel
theorem sourceP258L1024S2O0 : source (258,1024,2,0) = some P258L1024S2O0.box := by decide +kernel
theorem sourceP258L1024S3O0 : source (258,1024,3,0) = some P258L1024S3O0.box := by decide +kernel
theorem sourceP258L1031S0O0 : source (258,1031,0,0) = some P258L1031S0O0.box := by decide +kernel
theorem sourceP258L1031S1O0 : source (258,1031,1,0) = some P258L1031S1O0.box := by decide +kernel
theorem sourceP258L1354S0O0 : source (258,1354,0,0) = some P258L1354S0O0.box := by decide +kernel
theorem sourceP258L1354S1O0 : source (258,1354,1,0) = some P258L1354S1O0.box := by decide +kernel
theorem sourceP258L1354S2O0 : source (258,1354,2,0) = some P258L1354S2O0.box := by decide +kernel
theorem sourceP258L1354S3O0 : source (258,1354,3,0) = some P258L1354S3O0.box := by decide +kernel
theorem sourceP258L1354S4O0 : source (258,1354,4,0) = some P258L1354S4O0.box := by decide +kernel
theorem sourceP258L1354S5O0 : source (258,1354,5,0) = some P258L1354S5O0.box := by decide +kernel
theorem sourceP258L1354S6O0 : source (258,1354,6,0) = some P258L1354S6O0.box := by decide +kernel
theorem sourceP258L1495S0O0 : source (258,1495,0,0) = some P258L1495S0O0.box := by decide +kernel
theorem sourceP258L1495S1O0 : source (258,1495,1,0) = some P258L1495S1O0.box := by decide +kernel
theorem sourceP258L1495S2O0 : source (258,1495,2,0) = some P258L1495S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (258,1024,0,0) ∨ k = (258,1024,1,0) ∨ k = (258,1024,2,0) ∨ k = (258,1024,3,0) ∨ k = (258,1031,0,0) ∨ k = (258,1031,1,0) ∨ k = (258,1354,0,0) ∨ k = (258,1354,1,0) ∨ k = (258,1354,2,0) ∨ k = (258,1354,3,0) ∨ k = (258,1354,4,0) ∨ k = (258,1354,5,0) ∨ k = (258,1354,6,0) ∨ k = (258,1495,0,0) ∨ k = (258,1495,1,0) ∨ k = (258,1495,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0258.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P258L1024S0O0.box = b := Option.some.inj (sourceP258L1024S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1024S0O0 p w inside
  · subst k
    have same : P258L1024S1O0.box = b := Option.some.inj (sourceP258L1024S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1024S1O0 p w inside
  · subst k
    have same : P258L1024S2O0.box = b := Option.some.inj (sourceP258L1024S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1024S2O0 p w inside
  · subst k
    have same : P258L1024S3O0.box = b := Option.some.inj (sourceP258L1024S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1024S3O0 p w inside
  · subst k
    have same : P258L1031S0O0.box = b := Option.some.inj (sourceP258L1031S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1031S0O0 p w inside
  · subst k
    have same : P258L1031S1O0.box = b := Option.some.inj (sourceP258L1031S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1031S1O0 p w inside
  · subst k
    have same : P258L1354S0O0.box = b := Option.some.inj (sourceP258L1354S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1354S0O0 p w inside
  · subst k
    have same : P258L1354S1O0.box = b := Option.some.inj (sourceP258L1354S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1354S1O0 p w inside
  · subst k
    have same : P258L1354S2O0.box = b := Option.some.inj (sourceP258L1354S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1354S2O0 p w inside
  · subst k
    have same : P258L1354S3O0.box = b := Option.some.inj (sourceP258L1354S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1354S3O0 p w inside
  · subst k
    have same : P258L1354S4O0.box = b := Option.some.inj (sourceP258L1354S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1354S4O0 p w inside
  · subst k
    have same : P258L1354S5O0.box = b := Option.some.inj (sourceP258L1354S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1354S5O0 p w inside
  · subst k
    have same : P258L1354S6O0.box = b := Option.some.inj (sourceP258L1354S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1354S6O0 p w inside
  · subst k
    have same : P258L1495S0O0.box = b := Option.some.inj (sourceP258L1495S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1495S0O0 p w inside
  · subst k
    have same : P258L1495S1O0.box = b := Option.some.inj (sourceP258L1495S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1495S1O0 p w inside
  · subst k
    have same : P258L1495S2O0.box = b := Option.some.inj (sourceP258L1495S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0002.rowP258L1495S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0258Block0002
