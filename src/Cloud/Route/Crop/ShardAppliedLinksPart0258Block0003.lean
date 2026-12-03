import Cloud.Route.Crop.AppliedLinksPart0258Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0258Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((258,1495,3,0),P258L1495S3O0.box),((258,1495,4,0),P258L1495S4O0.box),((258,1495,5,0),P258L1495S5O0.box),((258,1495,6,0),P258L1495S6O0.box),((258,1495,7,0),P258L1495S7O0.box),((258,1495,8,0),P258L1495S8O0.box),((258,1495,9,0),P258L1495S9O0.box),((258,1495,10,0),P258L1495S10O0.box),((258,1495,11,0),P258L1495S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP258L1495S3O0 : source (258,1495,3,0) = some P258L1495S3O0.box := by decide +kernel
theorem sourceP258L1495S4O0 : source (258,1495,4,0) = some P258L1495S4O0.box := by decide +kernel
theorem sourceP258L1495S5O0 : source (258,1495,5,0) = some P258L1495S5O0.box := by decide +kernel
theorem sourceP258L1495S6O0 : source (258,1495,6,0) = some P258L1495S6O0.box := by decide +kernel
theorem sourceP258L1495S7O0 : source (258,1495,7,0) = some P258L1495S7O0.box := by decide +kernel
theorem sourceP258L1495S8O0 : source (258,1495,8,0) = some P258L1495S8O0.box := by decide +kernel
theorem sourceP258L1495S9O0 : source (258,1495,9,0) = some P258L1495S9O0.box := by decide +kernel
theorem sourceP258L1495S10O0 : source (258,1495,10,0) = some P258L1495S10O0.box := by decide +kernel
theorem sourceP258L1495S11O0 : source (258,1495,11,0) = some P258L1495S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (258,1495,3,0) ∨ k = (258,1495,4,0) ∨ k = (258,1495,5,0) ∨ k = (258,1495,6,0) ∨ k = (258,1495,7,0) ∨ k = (258,1495,8,0) ∨ k = (258,1495,9,0) ∨ k = (258,1495,10,0) ∨ k = (258,1495,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0258.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P258L1495S3O0.box = b := Option.some.inj (sourceP258L1495S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0003.rowP258L1495S3O0 p w inside
  · subst k
    have same : P258L1495S4O0.box = b := Option.some.inj (sourceP258L1495S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0003.rowP258L1495S4O0 p w inside
  · subst k
    have same : P258L1495S5O0.box = b := Option.some.inj (sourceP258L1495S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0003.rowP258L1495S5O0 p w inside
  · subst k
    have same : P258L1495S6O0.box = b := Option.some.inj (sourceP258L1495S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0003.rowP258L1495S6O0 p w inside
  · subst k
    have same : P258L1495S7O0.box = b := Option.some.inj (sourceP258L1495S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0003.rowP258L1495S7O0 p w inside
  · subst k
    have same : P258L1495S8O0.box = b := Option.some.inj (sourceP258L1495S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0003.rowP258L1495S8O0 p w inside
  · subst k
    have same : P258L1495S9O0.box = b := Option.some.inj (sourceP258L1495S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0003.rowP258L1495S9O0 p w inside
  · subst k
    have same : P258L1495S10O0.box = b := Option.some.inj (sourceP258L1495S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0003.rowP258L1495S10O0 p w inside
  · subst k
    have same : P258L1495S11O0.box = b := Option.some.inj (sourceP258L1495S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0003.rowP258L1495S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0258Block0003
