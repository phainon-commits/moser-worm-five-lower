import Cloud.Route.Crop.AppliedLinksPart0000Block0037
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11621,7,0),P0L11621S7O0.box),((0,11624,0,0),P0L11624S0O0.box),((0,11624,2,0),P0L11624S2O0.box),((0,11624,3,0),P0L11624S3O0.box),((0,11630,0,0),P0L11630S0O0.box),((0,11630,2,0),P0L11630S2O0.box),((0,11630,3,0),P0L11630S3O0.box),((0,11630,8,0),P0L11630S8O0.box),((0,11630,9,0),P0L11630S9O0.box),((0,11681,0,0),P0L11681S0O0.box),((0,11681,1,0),P0L11681S1O0.box),((0,11681,2,0),P0L11681S2O0.box),((0,11681,3,0),P0L11681S3O0.box),((0,11681,4,0),P0L11681S4O0.box),((0,11681,5,0),P0L11681S5O0.box),((0,11681,6,0),P0L11681S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11621S7O0 : source (0,11621,7,0) = some P0L11621S7O0.box := by decide +kernel
theorem sourceP0L11624S0O0 : source (0,11624,0,0) = some P0L11624S0O0.box := by decide +kernel
theorem sourceP0L11624S2O0 : source (0,11624,2,0) = some P0L11624S2O0.box := by decide +kernel
theorem sourceP0L11624S3O0 : source (0,11624,3,0) = some P0L11624S3O0.box := by decide +kernel
theorem sourceP0L11630S0O0 : source (0,11630,0,0) = some P0L11630S0O0.box := by decide +kernel
theorem sourceP0L11630S2O0 : source (0,11630,2,0) = some P0L11630S2O0.box := by decide +kernel
theorem sourceP0L11630S3O0 : source (0,11630,3,0) = some P0L11630S3O0.box := by decide +kernel
theorem sourceP0L11630S8O0 : source (0,11630,8,0) = some P0L11630S8O0.box := by decide +kernel
theorem sourceP0L11630S9O0 : source (0,11630,9,0) = some P0L11630S9O0.box := by decide +kernel
theorem sourceP0L11681S0O0 : source (0,11681,0,0) = some P0L11681S0O0.box := by decide +kernel
theorem sourceP0L11681S1O0 : source (0,11681,1,0) = some P0L11681S1O0.box := by decide +kernel
theorem sourceP0L11681S2O0 : source (0,11681,2,0) = some P0L11681S2O0.box := by decide +kernel
theorem sourceP0L11681S3O0 : source (0,11681,3,0) = some P0L11681S3O0.box := by decide +kernel
theorem sourceP0L11681S4O0 : source (0,11681,4,0) = some P0L11681S4O0.box := by decide +kernel
theorem sourceP0L11681S5O0 : source (0,11681,5,0) = some P0L11681S5O0.box := by decide +kernel
theorem sourceP0L11681S6O0 : source (0,11681,6,0) = some P0L11681S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11621,7,0) ∨ k = (0,11624,0,0) ∨ k = (0,11624,2,0) ∨ k = (0,11624,3,0) ∨ k = (0,11630,0,0) ∨ k = (0,11630,2,0) ∨ k = (0,11630,3,0) ∨ k = (0,11630,8,0) ∨ k = (0,11630,9,0) ∨ k = (0,11681,0,0) ∨ k = (0,11681,1,0) ∨ k = (0,11681,2,0) ∨ k = (0,11681,3,0) ∨ k = (0,11681,4,0) ∨ k = (0,11681,5,0) ∨ k = (0,11681,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11621S7O0.box = b := Option.some.inj (sourceP0L11621S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11621S7O0 p w inside
  · subst k
    have same : P0L11624S0O0.box = b := Option.some.inj (sourceP0L11624S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11624S0O0 p w inside
  · subst k
    have same : P0L11624S2O0.box = b := Option.some.inj (sourceP0L11624S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11624S2O0 p w inside
  · subst k
    have same : P0L11624S3O0.box = b := Option.some.inj (sourceP0L11624S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11624S3O0 p w inside
  · subst k
    have same : P0L11630S0O0.box = b := Option.some.inj (sourceP0L11630S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11630S0O0 p w inside
  · subst k
    have same : P0L11630S2O0.box = b := Option.some.inj (sourceP0L11630S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11630S2O0 p w inside
  · subst k
    have same : P0L11630S3O0.box = b := Option.some.inj (sourceP0L11630S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11630S3O0 p w inside
  · subst k
    have same : P0L11630S8O0.box = b := Option.some.inj (sourceP0L11630S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11630S8O0 p w inside
  · subst k
    have same : P0L11630S9O0.box = b := Option.some.inj (sourceP0L11630S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11630S9O0 p w inside
  · subst k
    have same : P0L11681S0O0.box = b := Option.some.inj (sourceP0L11681S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11681S0O0 p w inside
  · subst k
    have same : P0L11681S1O0.box = b := Option.some.inj (sourceP0L11681S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11681S1O0 p w inside
  · subst k
    have same : P0L11681S2O0.box = b := Option.some.inj (sourceP0L11681S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11681S2O0 p w inside
  · subst k
    have same : P0L11681S3O0.box = b := Option.some.inj (sourceP0L11681S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11681S3O0 p w inside
  · subst k
    have same : P0L11681S4O0.box = b := Option.some.inj (sourceP0L11681S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11681S4O0 p w inside
  · subst k
    have same : P0L11681S5O0.box = b := Option.some.inj (sourceP0L11681S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11681S5O0 p w inside
  · subst k
    have same : P0L11681S6O0.box = b := Option.some.inj (sourceP0L11681S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0037.rowP0L11681S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0037
