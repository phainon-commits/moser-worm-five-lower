import Cloud.Route.Crop.AppliedLinksPart0270Block0050
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0050
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,10687,9,0),P270L10687S9O0.box),((270,10687,10,0),P270L10687S10O0.box),((270,10689,1,0),P270L10689S1O0.box),((270,10689,2,0),P270L10689S2O0.box),((270,10833,0,0),P270L10833S0O0.box),((270,11143,2,0),P270L11143S2O0.box),((270,11143,3,0),P270L11143S3O0.box),((270,11315,1,0),P270L11315S1O0.box),((270,11315,2,0),P270L11315S2O0.box),((270,11317,1,0),P270L11317S1O0.box),((270,11317,2,0),P270L11317S2O0.box),((270,11317,3,0),P270L11317S3O0.box),((270,11317,4,0),P270L11317S4O0.box),((270,11317,5,0),P270L11317S5O0.box),((270,12351,5,0),P270L12351S5O0.box),((270,12351,7,0),P270L12351S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L10687S9O0 : source (270,10687,9,0) = some P270L10687S9O0.box := by decide +kernel
theorem sourceP270L10687S10O0 : source (270,10687,10,0) = some P270L10687S10O0.box := by decide +kernel
theorem sourceP270L10689S1O0 : source (270,10689,1,0) = some P270L10689S1O0.box := by decide +kernel
theorem sourceP270L10689S2O0 : source (270,10689,2,0) = some P270L10689S2O0.box := by decide +kernel
theorem sourceP270L10833S0O0 : source (270,10833,0,0) = some P270L10833S0O0.box := by decide +kernel
theorem sourceP270L11143S2O0 : source (270,11143,2,0) = some P270L11143S2O0.box := by decide +kernel
theorem sourceP270L11143S3O0 : source (270,11143,3,0) = some P270L11143S3O0.box := by decide +kernel
theorem sourceP270L11315S1O0 : source (270,11315,1,0) = some P270L11315S1O0.box := by decide +kernel
theorem sourceP270L11315S2O0 : source (270,11315,2,0) = some P270L11315S2O0.box := by decide +kernel
theorem sourceP270L11317S1O0 : source (270,11317,1,0) = some P270L11317S1O0.box := by decide +kernel
theorem sourceP270L11317S2O0 : source (270,11317,2,0) = some P270L11317S2O0.box := by decide +kernel
theorem sourceP270L11317S3O0 : source (270,11317,3,0) = some P270L11317S3O0.box := by decide +kernel
theorem sourceP270L11317S4O0 : source (270,11317,4,0) = some P270L11317S4O0.box := by decide +kernel
theorem sourceP270L11317S5O0 : source (270,11317,5,0) = some P270L11317S5O0.box := by decide +kernel
theorem sourceP270L12351S5O0 : source (270,12351,5,0) = some P270L12351S5O0.box := by decide +kernel
theorem sourceP270L12351S7O0 : source (270,12351,7,0) = some P270L12351S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,10687,9,0) ∨ k = (270,10687,10,0) ∨ k = (270,10689,1,0) ∨ k = (270,10689,2,0) ∨ k = (270,10833,0,0) ∨ k = (270,11143,2,0) ∨ k = (270,11143,3,0) ∨ k = (270,11315,1,0) ∨ k = (270,11315,2,0) ∨ k = (270,11317,1,0) ∨ k = (270,11317,2,0) ∨ k = (270,11317,3,0) ∨ k = (270,11317,4,0) ∨ k = (270,11317,5,0) ∨ k = (270,12351,5,0) ∨ k = (270,12351,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L10687S9O0.box = b := Option.some.inj (sourceP270L10687S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L10687S9O0 p w inside
  · subst k
    have same : P270L10687S10O0.box = b := Option.some.inj (sourceP270L10687S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L10687S10O0 p w inside
  · subst k
    have same : P270L10689S1O0.box = b := Option.some.inj (sourceP270L10689S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L10689S1O0 p w inside
  · subst k
    have same : P270L10689S2O0.box = b := Option.some.inj (sourceP270L10689S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L10689S2O0 p w inside
  · subst k
    have same : P270L10833S0O0.box = b := Option.some.inj (sourceP270L10833S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L10833S0O0 p w inside
  · subst k
    have same : P270L11143S2O0.box = b := Option.some.inj (sourceP270L11143S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L11143S2O0 p w inside
  · subst k
    have same : P270L11143S3O0.box = b := Option.some.inj (sourceP270L11143S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L11143S3O0 p w inside
  · subst k
    have same : P270L11315S1O0.box = b := Option.some.inj (sourceP270L11315S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L11315S1O0 p w inside
  · subst k
    have same : P270L11315S2O0.box = b := Option.some.inj (sourceP270L11315S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L11315S2O0 p w inside
  · subst k
    have same : P270L11317S1O0.box = b := Option.some.inj (sourceP270L11317S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L11317S1O0 p w inside
  · subst k
    have same : P270L11317S2O0.box = b := Option.some.inj (sourceP270L11317S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L11317S2O0 p w inside
  · subst k
    have same : P270L11317S3O0.box = b := Option.some.inj (sourceP270L11317S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L11317S3O0 p w inside
  · subst k
    have same : P270L11317S4O0.box = b := Option.some.inj (sourceP270L11317S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L11317S4O0 p w inside
  · subst k
    have same : P270L11317S5O0.box = b := Option.some.inj (sourceP270L11317S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L11317S5O0 p w inside
  · subst k
    have same : P270L12351S5O0.box = b := Option.some.inj (sourceP270L12351S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L12351S5O0 p w inside
  · subst k
    have same : P270L12351S7O0.box = b := Option.some.inj (sourceP270L12351S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0050.rowP270L12351S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0050
