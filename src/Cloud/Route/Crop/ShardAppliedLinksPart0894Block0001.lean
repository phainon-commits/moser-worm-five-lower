import Cloud.Route.Crop.AppliedLinksPart0894Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0894Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((894,1697,4,0),P894L1697S4O0.box),((894,1792,1,0),P894L1792S1O0.box),((894,1834,0,0),P894L1834S0O0.box),((894,1857,2,0),P894L1857S2O0.box),((894,1857,3,0),P894L1857S3O0.box),((894,1912,0,0),P894L1912S0O0.box),((894,2032,1,0),P894L2032S1O0.box),((894,2115,7,0),P894L2115S7O0.box),((894,2180,0,0),P894L2180S0O0.box),((894,2195,0,0),P894L2195S0O0.box),((894,2195,1,0),P894L2195S1O0.box),((894,2527,0,0),P894L2527S0O0.box),((894,2532,0,0),P894L2532S0O0.box),((894,2532,1,0),P894L2532S1O0.box),((894,2545,0,0),P894L2545S0O0.box),((894,2545,1,0),P894L2545S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP894L1697S4O0 : source (894,1697,4,0) = some P894L1697S4O0.box := by decide +kernel
theorem sourceP894L1792S1O0 : source (894,1792,1,0) = some P894L1792S1O0.box := by decide +kernel
theorem sourceP894L1834S0O0 : source (894,1834,0,0) = some P894L1834S0O0.box := by decide +kernel
theorem sourceP894L1857S2O0 : source (894,1857,2,0) = some P894L1857S2O0.box := by decide +kernel
theorem sourceP894L1857S3O0 : source (894,1857,3,0) = some P894L1857S3O0.box := by decide +kernel
theorem sourceP894L1912S0O0 : source (894,1912,0,0) = some P894L1912S0O0.box := by decide +kernel
theorem sourceP894L2032S1O0 : source (894,2032,1,0) = some P894L2032S1O0.box := by decide +kernel
theorem sourceP894L2115S7O0 : source (894,2115,7,0) = some P894L2115S7O0.box := by decide +kernel
theorem sourceP894L2180S0O0 : source (894,2180,0,0) = some P894L2180S0O0.box := by decide +kernel
theorem sourceP894L2195S0O0 : source (894,2195,0,0) = some P894L2195S0O0.box := by decide +kernel
theorem sourceP894L2195S1O0 : source (894,2195,1,0) = some P894L2195S1O0.box := by decide +kernel
theorem sourceP894L2527S0O0 : source (894,2527,0,0) = some P894L2527S0O0.box := by decide +kernel
theorem sourceP894L2532S0O0 : source (894,2532,0,0) = some P894L2532S0O0.box := by decide +kernel
theorem sourceP894L2532S1O0 : source (894,2532,1,0) = some P894L2532S1O0.box := by decide +kernel
theorem sourceP894L2545S0O0 : source (894,2545,0,0) = some P894L2545S0O0.box := by decide +kernel
theorem sourceP894L2545S1O0 : source (894,2545,1,0) = some P894L2545S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (894,1697,4,0) ∨ k = (894,1792,1,0) ∨ k = (894,1834,0,0) ∨ k = (894,1857,2,0) ∨ k = (894,1857,3,0) ∨ k = (894,1912,0,0) ∨ k = (894,2032,1,0) ∨ k = (894,2115,7,0) ∨ k = (894,2180,0,0) ∨ k = (894,2195,0,0) ∨ k = (894,2195,1,0) ∨ k = (894,2527,0,0) ∨ k = (894,2532,0,0) ∨ k = (894,2532,1,0) ∨ k = (894,2545,0,0) ∨ k = (894,2545,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0894.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P894L1697S4O0.box = b := Option.some.inj (sourceP894L1697S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L1697S4O0 p w inside
  · subst k
    have same : P894L1792S1O0.box = b := Option.some.inj (sourceP894L1792S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L1792S1O0 p w inside
  · subst k
    have same : P894L1834S0O0.box = b := Option.some.inj (sourceP894L1834S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L1834S0O0 p w inside
  · subst k
    have same : P894L1857S2O0.box = b := Option.some.inj (sourceP894L1857S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L1857S2O0 p w inside
  · subst k
    have same : P894L1857S3O0.box = b := Option.some.inj (sourceP894L1857S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L1857S3O0 p w inside
  · subst k
    have same : P894L1912S0O0.box = b := Option.some.inj (sourceP894L1912S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L1912S0O0 p w inside
  · subst k
    have same : P894L2032S1O0.box = b := Option.some.inj (sourceP894L2032S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L2032S1O0 p w inside
  · subst k
    have same : P894L2115S7O0.box = b := Option.some.inj (sourceP894L2115S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L2115S7O0 p w inside
  · subst k
    have same : P894L2180S0O0.box = b := Option.some.inj (sourceP894L2180S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L2180S0O0 p w inside
  · subst k
    have same : P894L2195S0O0.box = b := Option.some.inj (sourceP894L2195S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L2195S0O0 p w inside
  · subst k
    have same : P894L2195S1O0.box = b := Option.some.inj (sourceP894L2195S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L2195S1O0 p w inside
  · subst k
    have same : P894L2527S0O0.box = b := Option.some.inj (sourceP894L2527S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L2527S0O0 p w inside
  · subst k
    have same : P894L2532S0O0.box = b := Option.some.inj (sourceP894L2532S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L2532S0O0 p w inside
  · subst k
    have same : P894L2532S1O0.box = b := Option.some.inj (sourceP894L2532S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L2532S1O0 p w inside
  · subst k
    have same : P894L2545S0O0.box = b := Option.some.inj (sourceP894L2545S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L2545S0O0 p w inside
  · subst k
    have same : P894L2545S1O0.box = b := Option.some.inj (sourceP894L2545S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0001.rowP894L2545S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0894Block0001
