import Cloud.Route.Crop.AppliedLinksPart0014Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0014Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((14,466,13,0),P14L466S13O0.box),((14,466,19,0),P14L466S19O0.box),((14,532,0,0),P14L532S0O0.box),((14,532,1,0),P14L532S1O0.box),((14,532,2,0),P14L532S2O0.box),((14,532,3,0),P14L532S3O0.box),((14,532,4,0),P14L532S4O0.box),((14,532,5,0),P14L532S5O0.box),((14,545,0,0),P14L545S0O0.box),((14,545,1,0),P14L545S1O0.box),((14,553,0,0),P14L553S0O0.box),((14,553,1,0),P14L553S1O0.box),((14,553,2,0),P14L553S2O0.box),((14,553,3,0),P14L553S3O0.box),((14,553,4,0),P14L553S4O0.box),((14,553,5,0),P14L553S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP14L466S13O0 : source (14,466,13,0) = some P14L466S13O0.box := by decide +kernel
theorem sourceP14L466S19O0 : source (14,466,19,0) = some P14L466S19O0.box := by decide +kernel
theorem sourceP14L532S0O0 : source (14,532,0,0) = some P14L532S0O0.box := by decide +kernel
theorem sourceP14L532S1O0 : source (14,532,1,0) = some P14L532S1O0.box := by decide +kernel
theorem sourceP14L532S2O0 : source (14,532,2,0) = some P14L532S2O0.box := by decide +kernel
theorem sourceP14L532S3O0 : source (14,532,3,0) = some P14L532S3O0.box := by decide +kernel
theorem sourceP14L532S4O0 : source (14,532,4,0) = some P14L532S4O0.box := by decide +kernel
theorem sourceP14L532S5O0 : source (14,532,5,0) = some P14L532S5O0.box := by decide +kernel
theorem sourceP14L545S0O0 : source (14,545,0,0) = some P14L545S0O0.box := by decide +kernel
theorem sourceP14L545S1O0 : source (14,545,1,0) = some P14L545S1O0.box := by decide +kernel
theorem sourceP14L553S0O0 : source (14,553,0,0) = some P14L553S0O0.box := by decide +kernel
theorem sourceP14L553S1O0 : source (14,553,1,0) = some P14L553S1O0.box := by decide +kernel
theorem sourceP14L553S2O0 : source (14,553,2,0) = some P14L553S2O0.box := by decide +kernel
theorem sourceP14L553S3O0 : source (14,553,3,0) = some P14L553S3O0.box := by decide +kernel
theorem sourceP14L553S4O0 : source (14,553,4,0) = some P14L553S4O0.box := by decide +kernel
theorem sourceP14L553S5O0 : source (14,553,5,0) = some P14L553S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (14,466,13,0) ∨ k = (14,466,19,0) ∨ k = (14,532,0,0) ∨ k = (14,532,1,0) ∨ k = (14,532,2,0) ∨ k = (14,532,3,0) ∨ k = (14,532,4,0) ∨ k = (14,532,5,0) ∨ k = (14,545,0,0) ∨ k = (14,545,1,0) ∨ k = (14,553,0,0) ∨ k = (14,553,1,0) ∨ k = (14,553,2,0) ∨ k = (14,553,3,0) ∨ k = (14,553,4,0) ∨ k = (14,553,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0014.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P14L466S13O0.box = b := Option.some.inj (sourceP14L466S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L466S13O0 p w inside
  · subst k
    have same : P14L466S19O0.box = b := Option.some.inj (sourceP14L466S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L466S19O0 p w inside
  · subst k
    have same : P14L532S0O0.box = b := Option.some.inj (sourceP14L532S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L532S0O0 p w inside
  · subst k
    have same : P14L532S1O0.box = b := Option.some.inj (sourceP14L532S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L532S1O0 p w inside
  · subst k
    have same : P14L532S2O0.box = b := Option.some.inj (sourceP14L532S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L532S2O0 p w inside
  · subst k
    have same : P14L532S3O0.box = b := Option.some.inj (sourceP14L532S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L532S3O0 p w inside
  · subst k
    have same : P14L532S4O0.box = b := Option.some.inj (sourceP14L532S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L532S4O0 p w inside
  · subst k
    have same : P14L532S5O0.box = b := Option.some.inj (sourceP14L532S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L532S5O0 p w inside
  · subst k
    have same : P14L545S0O0.box = b := Option.some.inj (sourceP14L545S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L545S0O0 p w inside
  · subst k
    have same : P14L545S1O0.box = b := Option.some.inj (sourceP14L545S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L545S1O0 p w inside
  · subst k
    have same : P14L553S0O0.box = b := Option.some.inj (sourceP14L553S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L553S0O0 p w inside
  · subst k
    have same : P14L553S1O0.box = b := Option.some.inj (sourceP14L553S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L553S1O0 p w inside
  · subst k
    have same : P14L553S2O0.box = b := Option.some.inj (sourceP14L553S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L553S2O0 p w inside
  · subst k
    have same : P14L553S3O0.box = b := Option.some.inj (sourceP14L553S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L553S3O0 p w inside
  · subst k
    have same : P14L553S4O0.box = b := Option.some.inj (sourceP14L553S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L553S4O0 p w inside
  · subst k
    have same : P14L553S5O0.box = b := Option.some.inj (sourceP14L553S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0014Block0000.rowP14L553S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0014Block0000
