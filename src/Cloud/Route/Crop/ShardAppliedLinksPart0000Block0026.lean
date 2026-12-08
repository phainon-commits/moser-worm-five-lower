import Cloud.Route.Crop.AppliedLinksPart0000Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,10013,28,0),P0L10013S28O0.box),((0,10013,29,0),P0L10013S29O0.box),((0,10013,30,0),P0L10013S30O0.box),((0,10022,0,0),P0L10022S0O0.box),((0,10022,1,0),P0L10022S1O0.box),((0,10022,2,0),P0L10022S2O0.box),((0,10022,3,0),P0L10022S3O0.box),((0,10022,4,0),P0L10022S4O0.box),((0,10022,5,0),P0L10022S5O0.box),((0,10030,0,0),P0L10030S0O0.box),((0,10030,1,0),P0L10030S1O0.box),((0,10030,2,0),P0L10030S2O0.box),((0,10030,4,0),P0L10030S4O0.box),((0,10030,5,0),P0L10030S5O0.box),((0,10030,6,0),P0L10030S6O0.box),((0,10048,0,0),P0L10048S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L10013S28O0 : source (0,10013,28,0) = some P0L10013S28O0.box := by decide +kernel
theorem sourceP0L10013S29O0 : source (0,10013,29,0) = some P0L10013S29O0.box := by decide +kernel
theorem sourceP0L10013S30O0 : source (0,10013,30,0) = some P0L10013S30O0.box := by decide +kernel
theorem sourceP0L10022S0O0 : source (0,10022,0,0) = some P0L10022S0O0.box := by decide +kernel
theorem sourceP0L10022S1O0 : source (0,10022,1,0) = some P0L10022S1O0.box := by decide +kernel
theorem sourceP0L10022S2O0 : source (0,10022,2,0) = some P0L10022S2O0.box := by decide +kernel
theorem sourceP0L10022S3O0 : source (0,10022,3,0) = some P0L10022S3O0.box := by decide +kernel
theorem sourceP0L10022S4O0 : source (0,10022,4,0) = some P0L10022S4O0.box := by decide +kernel
theorem sourceP0L10022S5O0 : source (0,10022,5,0) = some P0L10022S5O0.box := by decide +kernel
theorem sourceP0L10030S0O0 : source (0,10030,0,0) = some P0L10030S0O0.box := by decide +kernel
theorem sourceP0L10030S1O0 : source (0,10030,1,0) = some P0L10030S1O0.box := by decide +kernel
theorem sourceP0L10030S2O0 : source (0,10030,2,0) = some P0L10030S2O0.box := by decide +kernel
theorem sourceP0L10030S4O0 : source (0,10030,4,0) = some P0L10030S4O0.box := by decide +kernel
theorem sourceP0L10030S5O0 : source (0,10030,5,0) = some P0L10030S5O0.box := by decide +kernel
theorem sourceP0L10030S6O0 : source (0,10030,6,0) = some P0L10030S6O0.box := by decide +kernel
theorem sourceP0L10048S0O0 : source (0,10048,0,0) = some P0L10048S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,10013,28,0) ∨ k = (0,10013,29,0) ∨ k = (0,10013,30,0) ∨ k = (0,10022,0,0) ∨ k = (0,10022,1,0) ∨ k = (0,10022,2,0) ∨ k = (0,10022,3,0) ∨ k = (0,10022,4,0) ∨ k = (0,10022,5,0) ∨ k = (0,10030,0,0) ∨ k = (0,10030,1,0) ∨ k = (0,10030,2,0) ∨ k = (0,10030,4,0) ∨ k = (0,10030,5,0) ∨ k = (0,10030,6,0) ∨ k = (0,10048,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L10013S28O0.box = b := Option.some.inj (sourceP0L10013S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10013S28O0 p w inside
  · subst k
    have same : P0L10013S29O0.box = b := Option.some.inj (sourceP0L10013S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10013S29O0 p w inside
  · subst k
    have same : P0L10013S30O0.box = b := Option.some.inj (sourceP0L10013S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10013S30O0 p w inside
  · subst k
    have same : P0L10022S0O0.box = b := Option.some.inj (sourceP0L10022S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10022S0O0 p w inside
  · subst k
    have same : P0L10022S1O0.box = b := Option.some.inj (sourceP0L10022S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10022S1O0 p w inside
  · subst k
    have same : P0L10022S2O0.box = b := Option.some.inj (sourceP0L10022S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10022S2O0 p w inside
  · subst k
    have same : P0L10022S3O0.box = b := Option.some.inj (sourceP0L10022S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10022S3O0 p w inside
  · subst k
    have same : P0L10022S4O0.box = b := Option.some.inj (sourceP0L10022S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10022S4O0 p w inside
  · subst k
    have same : P0L10022S5O0.box = b := Option.some.inj (sourceP0L10022S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10022S5O0 p w inside
  · subst k
    have same : P0L10030S0O0.box = b := Option.some.inj (sourceP0L10030S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10030S0O0 p w inside
  · subst k
    have same : P0L10030S1O0.box = b := Option.some.inj (sourceP0L10030S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10030S1O0 p w inside
  · subst k
    have same : P0L10030S2O0.box = b := Option.some.inj (sourceP0L10030S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10030S2O0 p w inside
  · subst k
    have same : P0L10030S4O0.box = b := Option.some.inj (sourceP0L10030S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10030S4O0 p w inside
  · subst k
    have same : P0L10030S5O0.box = b := Option.some.inj (sourceP0L10030S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10030S5O0 p w inside
  · subst k
    have same : P0L10030S6O0.box = b := Option.some.inj (sourceP0L10030S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10030S6O0 p w inside
  · subst k
    have same : P0L10048S0O0.box = b := Option.some.inj (sourceP0L10048S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0026.rowP0L10048S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0026
