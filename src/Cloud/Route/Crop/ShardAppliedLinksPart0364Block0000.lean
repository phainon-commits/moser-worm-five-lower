import Cloud.Route.Crop.AppliedLinksPart0364Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0364Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((364,189,0,0),P364L189S0O0.box),((364,189,1,0),P364L189S1O0.box),((364,189,2,0),P364L189S2O0.box),((364,189,3,0),P364L189S3O0.box),((364,189,4,0),P364L189S4O0.box),((364,190,0,0),P364L190S0O0.box),((364,190,1,0),P364L190S1O0.box),((364,206,0,0),P364L206S0O0.box),((364,206,3,0),P364L206S3O0.box),((364,206,4,0),P364L206S4O0.box),((364,206,5,0),P364L206S5O0.box),((364,860,0,0),P364L860S0O0.box),((364,860,1,0),P364L860S1O0.box),((364,860,3,0),P364L860S3O0.box),((364,863,0,0),P364L863S0O0.box),((364,863,1,0),P364L863S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP364L189S0O0 : source (364,189,0,0) = some P364L189S0O0.box := by decide +kernel
theorem sourceP364L189S1O0 : source (364,189,1,0) = some P364L189S1O0.box := by decide +kernel
theorem sourceP364L189S2O0 : source (364,189,2,0) = some P364L189S2O0.box := by decide +kernel
theorem sourceP364L189S3O0 : source (364,189,3,0) = some P364L189S3O0.box := by decide +kernel
theorem sourceP364L189S4O0 : source (364,189,4,0) = some P364L189S4O0.box := by decide +kernel
theorem sourceP364L190S0O0 : source (364,190,0,0) = some P364L190S0O0.box := by decide +kernel
theorem sourceP364L190S1O0 : source (364,190,1,0) = some P364L190S1O0.box := by decide +kernel
theorem sourceP364L206S0O0 : source (364,206,0,0) = some P364L206S0O0.box := by decide +kernel
theorem sourceP364L206S3O0 : source (364,206,3,0) = some P364L206S3O0.box := by decide +kernel
theorem sourceP364L206S4O0 : source (364,206,4,0) = some P364L206S4O0.box := by decide +kernel
theorem sourceP364L206S5O0 : source (364,206,5,0) = some P364L206S5O0.box := by decide +kernel
theorem sourceP364L860S0O0 : source (364,860,0,0) = some P364L860S0O0.box := by decide +kernel
theorem sourceP364L860S1O0 : source (364,860,1,0) = some P364L860S1O0.box := by decide +kernel
theorem sourceP364L860S3O0 : source (364,860,3,0) = some P364L860S3O0.box := by decide +kernel
theorem sourceP364L863S0O0 : source (364,863,0,0) = some P364L863S0O0.box := by decide +kernel
theorem sourceP364L863S1O0 : source (364,863,1,0) = some P364L863S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (364,189,0,0) ∨ k = (364,189,1,0) ∨ k = (364,189,2,0) ∨ k = (364,189,3,0) ∨ k = (364,189,4,0) ∨ k = (364,190,0,0) ∨ k = (364,190,1,0) ∨ k = (364,206,0,0) ∨ k = (364,206,3,0) ∨ k = (364,206,4,0) ∨ k = (364,206,5,0) ∨ k = (364,860,0,0) ∨ k = (364,860,1,0) ∨ k = (364,860,3,0) ∨ k = (364,863,0,0) ∨ k = (364,863,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0364.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P364L189S0O0.box = b := Option.some.inj (sourceP364L189S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L189S0O0 p w inside
  · subst k
    have same : P364L189S1O0.box = b := Option.some.inj (sourceP364L189S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L189S1O0 p w inside
  · subst k
    have same : P364L189S2O0.box = b := Option.some.inj (sourceP364L189S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L189S2O0 p w inside
  · subst k
    have same : P364L189S3O0.box = b := Option.some.inj (sourceP364L189S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L189S3O0 p w inside
  · subst k
    have same : P364L189S4O0.box = b := Option.some.inj (sourceP364L189S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L189S4O0 p w inside
  · subst k
    have same : P364L190S0O0.box = b := Option.some.inj (sourceP364L190S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L190S0O0 p w inside
  · subst k
    have same : P364L190S1O0.box = b := Option.some.inj (sourceP364L190S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L190S1O0 p w inside
  · subst k
    have same : P364L206S0O0.box = b := Option.some.inj (sourceP364L206S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L206S0O0 p w inside
  · subst k
    have same : P364L206S3O0.box = b := Option.some.inj (sourceP364L206S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L206S3O0 p w inside
  · subst k
    have same : P364L206S4O0.box = b := Option.some.inj (sourceP364L206S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L206S4O0 p w inside
  · subst k
    have same : P364L206S5O0.box = b := Option.some.inj (sourceP364L206S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L206S5O0 p w inside
  · subst k
    have same : P364L860S0O0.box = b := Option.some.inj (sourceP364L860S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L860S0O0 p w inside
  · subst k
    have same : P364L860S1O0.box = b := Option.some.inj (sourceP364L860S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L860S1O0 p w inside
  · subst k
    have same : P364L860S3O0.box = b := Option.some.inj (sourceP364L860S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L860S3O0 p w inside
  · subst k
    have same : P364L863S0O0.box = b := Option.some.inj (sourceP364L863S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L863S0O0 p w inside
  · subst k
    have same : P364L863S1O0.box = b := Option.some.inj (sourceP364L863S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0000.rowP364L863S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0364Block0000
