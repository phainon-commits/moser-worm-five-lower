import Cloud.Route.Crop.AppliedLinksPart0302Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((302,169,0,0),P302L169S0O0.box),((302,264,0,0),P302L264S0O0.box),((302,266,3,0),P302L266S3O0.box),((302,266,4,0),P302L266S4O0.box),((302,282,0,0),P302L282S0O0.box),((302,282,1,0),P302L282S1O0.box),((302,285,0,0),P302L285S0O0.box),((302,285,1,0),P302L285S1O0.box),((302,285,3,0),P302L285S3O0.box),((302,310,0,0),P302L310S0O0.box),((302,325,4,0),P302L325S4O0.box),((302,339,0,0),P302L339S0O0.box),((302,351,6,0),P302L351S6O0.box),((302,352,0,0),P302L352S0O0.box),((302,352,6,0),P302L352S6O0.box),((302,363,5,0),P302L363S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP302L169S0O0 : source (302,169,0,0) = some P302L169S0O0.box := by decide +kernel
theorem sourceP302L264S0O0 : source (302,264,0,0) = some P302L264S0O0.box := by decide +kernel
theorem sourceP302L266S3O0 : source (302,266,3,0) = some P302L266S3O0.box := by decide +kernel
theorem sourceP302L266S4O0 : source (302,266,4,0) = some P302L266S4O0.box := by decide +kernel
theorem sourceP302L282S0O0 : source (302,282,0,0) = some P302L282S0O0.box := by decide +kernel
theorem sourceP302L282S1O0 : source (302,282,1,0) = some P302L282S1O0.box := by decide +kernel
theorem sourceP302L285S0O0 : source (302,285,0,0) = some P302L285S0O0.box := by decide +kernel
theorem sourceP302L285S1O0 : source (302,285,1,0) = some P302L285S1O0.box := by decide +kernel
theorem sourceP302L285S3O0 : source (302,285,3,0) = some P302L285S3O0.box := by decide +kernel
theorem sourceP302L310S0O0 : source (302,310,0,0) = some P302L310S0O0.box := by decide +kernel
theorem sourceP302L325S4O0 : source (302,325,4,0) = some P302L325S4O0.box := by decide +kernel
theorem sourceP302L339S0O0 : source (302,339,0,0) = some P302L339S0O0.box := by decide +kernel
theorem sourceP302L351S6O0 : source (302,351,6,0) = some P302L351S6O0.box := by decide +kernel
theorem sourceP302L352S0O0 : source (302,352,0,0) = some P302L352S0O0.box := by decide +kernel
theorem sourceP302L352S6O0 : source (302,352,6,0) = some P302L352S6O0.box := by decide +kernel
theorem sourceP302L363S5O0 : source (302,363,5,0) = some P302L363S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (302,169,0,0) ∨ k = (302,264,0,0) ∨ k = (302,266,3,0) ∨ k = (302,266,4,0) ∨ k = (302,282,0,0) ∨ k = (302,282,1,0) ∨ k = (302,285,0,0) ∨ k = (302,285,1,0) ∨ k = (302,285,3,0) ∨ k = (302,310,0,0) ∨ k = (302,325,4,0) ∨ k = (302,339,0,0) ∨ k = (302,351,6,0) ∨ k = (302,352,0,0) ∨ k = (302,352,6,0) ∨ k = (302,363,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0302.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P302L169S0O0.box = b := Option.some.inj (sourceP302L169S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L169S0O0 p w inside
  · subst k
    have same : P302L264S0O0.box = b := Option.some.inj (sourceP302L264S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L264S0O0 p w inside
  · subst k
    have same : P302L266S3O0.box = b := Option.some.inj (sourceP302L266S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L266S3O0 p w inside
  · subst k
    have same : P302L266S4O0.box = b := Option.some.inj (sourceP302L266S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L266S4O0 p w inside
  · subst k
    have same : P302L282S0O0.box = b := Option.some.inj (sourceP302L282S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L282S0O0 p w inside
  · subst k
    have same : P302L282S1O0.box = b := Option.some.inj (sourceP302L282S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L282S1O0 p w inside
  · subst k
    have same : P302L285S0O0.box = b := Option.some.inj (sourceP302L285S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L285S0O0 p w inside
  · subst k
    have same : P302L285S1O0.box = b := Option.some.inj (sourceP302L285S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L285S1O0 p w inside
  · subst k
    have same : P302L285S3O0.box = b := Option.some.inj (sourceP302L285S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L285S3O0 p w inside
  · subst k
    have same : P302L310S0O0.box = b := Option.some.inj (sourceP302L310S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L310S0O0 p w inside
  · subst k
    have same : P302L325S4O0.box = b := Option.some.inj (sourceP302L325S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L325S4O0 p w inside
  · subst k
    have same : P302L339S0O0.box = b := Option.some.inj (sourceP302L339S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L339S0O0 p w inside
  · subst k
    have same : P302L351S6O0.box = b := Option.some.inj (sourceP302L351S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L351S6O0 p w inside
  · subst k
    have same : P302L352S0O0.box = b := Option.some.inj (sourceP302L352S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L352S0O0 p w inside
  · subst k
    have same : P302L352S6O0.box = b := Option.some.inj (sourceP302L352S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L352S6O0 p w inside
  · subst k
    have same : P302L363S5O0.box = b := Option.some.inj (sourceP302L363S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0000.rowP302L363S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0000
