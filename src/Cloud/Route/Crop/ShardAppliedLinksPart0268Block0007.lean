import Cloud.Route.Crop.AppliedLinksPart0268Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((268,3042,0,0),P268L3042S0O0.box),((268,3042,1,0),P268L3042S1O0.box),((268,3042,2,0),P268L3042S2O0.box),((268,3042,8,0),P268L3042S8O0.box),((268,3042,9,0),P268L3042S9O0.box),((268,3042,13,0),P268L3042S13O0.box),((268,3161,0,0),P268L3161S0O0.box),((268,3161,1,0),P268L3161S1O0.box),((268,3161,2,0),P268L3161S2O0.box),((268,3161,3,0),P268L3161S3O0.box),((268,3161,4,0),P268L3161S4O0.box),((268,3161,5,0),P268L3161S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP268L3042S0O0 : source (268,3042,0,0) = some P268L3042S0O0.box := by decide +kernel
theorem sourceP268L3042S1O0 : source (268,3042,1,0) = some P268L3042S1O0.box := by decide +kernel
theorem sourceP268L3042S2O0 : source (268,3042,2,0) = some P268L3042S2O0.box := by decide +kernel
theorem sourceP268L3042S8O0 : source (268,3042,8,0) = some P268L3042S8O0.box := by decide +kernel
theorem sourceP268L3042S9O0 : source (268,3042,9,0) = some P268L3042S9O0.box := by decide +kernel
theorem sourceP268L3042S13O0 : source (268,3042,13,0) = some P268L3042S13O0.box := by decide +kernel
theorem sourceP268L3161S0O0 : source (268,3161,0,0) = some P268L3161S0O0.box := by decide +kernel
theorem sourceP268L3161S1O0 : source (268,3161,1,0) = some P268L3161S1O0.box := by decide +kernel
theorem sourceP268L3161S2O0 : source (268,3161,2,0) = some P268L3161S2O0.box := by decide +kernel
theorem sourceP268L3161S3O0 : source (268,3161,3,0) = some P268L3161S3O0.box := by decide +kernel
theorem sourceP268L3161S4O0 : source (268,3161,4,0) = some P268L3161S4O0.box := by decide +kernel
theorem sourceP268L3161S5O0 : source (268,3161,5,0) = some P268L3161S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (268,3042,0,0) ∨ k = (268,3042,1,0) ∨ k = (268,3042,2,0) ∨ k = (268,3042,8,0) ∨ k = (268,3042,9,0) ∨ k = (268,3042,13,0) ∨ k = (268,3161,0,0) ∨ k = (268,3161,1,0) ∨ k = (268,3161,2,0) ∨ k = (268,3161,3,0) ∨ k = (268,3161,4,0) ∨ k = (268,3161,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0268.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · subst k
    have same : P268L3042S0O0.box = b := Option.some.inj (sourceP268L3042S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3042S0O0 p w inside
  · subst k
    have same : P268L3042S1O0.box = b := Option.some.inj (sourceP268L3042S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3042S1O0 p w inside
  · subst k
    have same : P268L3042S2O0.box = b := Option.some.inj (sourceP268L3042S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3042S2O0 p w inside
  · subst k
    have same : P268L3042S8O0.box = b := Option.some.inj (sourceP268L3042S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3042S8O0 p w inside
  · subst k
    have same : P268L3042S9O0.box = b := Option.some.inj (sourceP268L3042S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3042S9O0 p w inside
  · subst k
    have same : P268L3042S13O0.box = b := Option.some.inj (sourceP268L3042S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3042S13O0 p w inside
  · subst k
    have same : P268L3161S0O0.box = b := Option.some.inj (sourceP268L3161S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3161S0O0 p w inside
  · subst k
    have same : P268L3161S1O0.box = b := Option.some.inj (sourceP268L3161S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3161S1O0 p w inside
  · subst k
    have same : P268L3161S2O0.box = b := Option.some.inj (sourceP268L3161S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3161S2O0 p w inside
  · subst k
    have same : P268L3161S3O0.box = b := Option.some.inj (sourceP268L3161S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3161S3O0 p w inside
  · subst k
    have same : P268L3161S4O0.box = b := Option.some.inj (sourceP268L3161S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3161S4O0 p w inside
  · subst k
    have same : P268L3161S5O0.box = b := Option.some.inj (sourceP268L3161S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0007.rowP268L3161S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0007
