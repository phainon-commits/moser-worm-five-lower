import Cloud.Route.Crop.AppliedLinksPart0270Block0049
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0049
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,10155,1,0),P270L10155S1O0.box),((270,10353,1,0),P270L10353S1O0.box),((270,10353,3,0),P270L10353S3O0.box),((270,10353,4,0),P270L10353S4O0.box),((270,10353,5,0),P270L10353S5O0.box),((270,10353,7,0),P270L10353S7O0.box),((270,10353,13,0),P270L10353S13O0.box),((270,10355,1,0),P270L10355S1O0.box),((270,10356,8,0),P270L10356S8O0.box),((270,10359,7,0),P270L10359S7O0.box),((270,10386,1,0),P270L10386S1O0.box),((270,10685,12,0),P270L10685S12O0.box),((270,10685,13,0),P270L10685S13O0.box),((270,10685,14,0),P270L10685S14O0.box),((270,10687,5,0),P270L10687S5O0.box),((270,10687,6,0),P270L10687S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L10155S1O0 : source (270,10155,1,0) = some P270L10155S1O0.box := by decide +kernel
theorem sourceP270L10353S1O0 : source (270,10353,1,0) = some P270L10353S1O0.box := by decide +kernel
theorem sourceP270L10353S3O0 : source (270,10353,3,0) = some P270L10353S3O0.box := by decide +kernel
theorem sourceP270L10353S4O0 : source (270,10353,4,0) = some P270L10353S4O0.box := by decide +kernel
theorem sourceP270L10353S5O0 : source (270,10353,5,0) = some P270L10353S5O0.box := by decide +kernel
theorem sourceP270L10353S7O0 : source (270,10353,7,0) = some P270L10353S7O0.box := by decide +kernel
theorem sourceP270L10353S13O0 : source (270,10353,13,0) = some P270L10353S13O0.box := by decide +kernel
theorem sourceP270L10355S1O0 : source (270,10355,1,0) = some P270L10355S1O0.box := by decide +kernel
theorem sourceP270L10356S8O0 : source (270,10356,8,0) = some P270L10356S8O0.box := by decide +kernel
theorem sourceP270L10359S7O0 : source (270,10359,7,0) = some P270L10359S7O0.box := by decide +kernel
theorem sourceP270L10386S1O0 : source (270,10386,1,0) = some P270L10386S1O0.box := by decide +kernel
theorem sourceP270L10685S12O0 : source (270,10685,12,0) = some P270L10685S12O0.box := by decide +kernel
theorem sourceP270L10685S13O0 : source (270,10685,13,0) = some P270L10685S13O0.box := by decide +kernel
theorem sourceP270L10685S14O0 : source (270,10685,14,0) = some P270L10685S14O0.box := by decide +kernel
theorem sourceP270L10687S5O0 : source (270,10687,5,0) = some P270L10687S5O0.box := by decide +kernel
theorem sourceP270L10687S6O0 : source (270,10687,6,0) = some P270L10687S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,10155,1,0) ∨ k = (270,10353,1,0) ∨ k = (270,10353,3,0) ∨ k = (270,10353,4,0) ∨ k = (270,10353,5,0) ∨ k = (270,10353,7,0) ∨ k = (270,10353,13,0) ∨ k = (270,10355,1,0) ∨ k = (270,10356,8,0) ∨ k = (270,10359,7,0) ∨ k = (270,10386,1,0) ∨ k = (270,10685,12,0) ∨ k = (270,10685,13,0) ∨ k = (270,10685,14,0) ∨ k = (270,10687,5,0) ∨ k = (270,10687,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L10155S1O0.box = b := Option.some.inj (sourceP270L10155S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10155S1O0 p w inside
  · subst k
    have same : P270L10353S1O0.box = b := Option.some.inj (sourceP270L10353S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10353S1O0 p w inside
  · subst k
    have same : P270L10353S3O0.box = b := Option.some.inj (sourceP270L10353S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10353S3O0 p w inside
  · subst k
    have same : P270L10353S4O0.box = b := Option.some.inj (sourceP270L10353S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10353S4O0 p w inside
  · subst k
    have same : P270L10353S5O0.box = b := Option.some.inj (sourceP270L10353S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10353S5O0 p w inside
  · subst k
    have same : P270L10353S7O0.box = b := Option.some.inj (sourceP270L10353S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10353S7O0 p w inside
  · subst k
    have same : P270L10353S13O0.box = b := Option.some.inj (sourceP270L10353S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10353S13O0 p w inside
  · subst k
    have same : P270L10355S1O0.box = b := Option.some.inj (sourceP270L10355S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10355S1O0 p w inside
  · subst k
    have same : P270L10356S8O0.box = b := Option.some.inj (sourceP270L10356S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10356S8O0 p w inside
  · subst k
    have same : P270L10359S7O0.box = b := Option.some.inj (sourceP270L10359S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10359S7O0 p w inside
  · subst k
    have same : P270L10386S1O0.box = b := Option.some.inj (sourceP270L10386S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10386S1O0 p w inside
  · subst k
    have same : P270L10685S12O0.box = b := Option.some.inj (sourceP270L10685S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10685S12O0 p w inside
  · subst k
    have same : P270L10685S13O0.box = b := Option.some.inj (sourceP270L10685S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10685S13O0 p w inside
  · subst k
    have same : P270L10685S14O0.box = b := Option.some.inj (sourceP270L10685S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10685S14O0 p w inside
  · subst k
    have same : P270L10687S5O0.box = b := Option.some.inj (sourceP270L10687S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10687S5O0 p w inside
  · subst k
    have same : P270L10687S6O0.box = b := Option.some.inj (sourceP270L10687S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0049.rowP270L10687S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0049
