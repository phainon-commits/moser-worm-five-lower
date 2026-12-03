import Cloud.Route.Crop.AppliedLinksPart0625Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,1710,24,0),P625L1710S24O0.box),((625,1710,25,0),P625L1710S25O0.box),((625,1710,26,0),P625L1710S26O0.box),((625,1710,27,0),P625L1710S27O0.box),((625,1717,1,0),P625L1717S1O0.box),((625,1720,4,0),P625L1720S4O0.box),((625,1720,5,0),P625L1720S5O0.box),((625,1723,3,0),P625L1723S3O0.box),((625,1726,1,0),P625L1726S1O0.box),((625,1726,8,0),P625L1726S8O0.box),((625,1726,9,0),P625L1726S9O0.box),((625,1726,10,0),P625L1726S10O0.box),((625,1728,0,0),P625L1728S0O0.box),((625,1728,7,0),P625L1728S7O0.box),((625,1728,8,0),P625L1728S8O0.box),((625,1732,1,0),P625L1732S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L1710S24O0 : source (625,1710,24,0) = some P625L1710S24O0.box := by decide +kernel
theorem sourceP625L1710S25O0 : source (625,1710,25,0) = some P625L1710S25O0.box := by decide +kernel
theorem sourceP625L1710S26O0 : source (625,1710,26,0) = some P625L1710S26O0.box := by decide +kernel
theorem sourceP625L1710S27O0 : source (625,1710,27,0) = some P625L1710S27O0.box := by decide +kernel
theorem sourceP625L1717S1O0 : source (625,1717,1,0) = some P625L1717S1O0.box := by decide +kernel
theorem sourceP625L1720S4O0 : source (625,1720,4,0) = some P625L1720S4O0.box := by decide +kernel
theorem sourceP625L1720S5O0 : source (625,1720,5,0) = some P625L1720S5O0.box := by decide +kernel
theorem sourceP625L1723S3O0 : source (625,1723,3,0) = some P625L1723S3O0.box := by decide +kernel
theorem sourceP625L1726S1O0 : source (625,1726,1,0) = some P625L1726S1O0.box := by decide +kernel
theorem sourceP625L1726S8O0 : source (625,1726,8,0) = some P625L1726S8O0.box := by decide +kernel
theorem sourceP625L1726S9O0 : source (625,1726,9,0) = some P625L1726S9O0.box := by decide +kernel
theorem sourceP625L1726S10O0 : source (625,1726,10,0) = some P625L1726S10O0.box := by decide +kernel
theorem sourceP625L1728S0O0 : source (625,1728,0,0) = some P625L1728S0O0.box := by decide +kernel
theorem sourceP625L1728S7O0 : source (625,1728,7,0) = some P625L1728S7O0.box := by decide +kernel
theorem sourceP625L1728S8O0 : source (625,1728,8,0) = some P625L1728S8O0.box := by decide +kernel
theorem sourceP625L1732S1O0 : source (625,1732,1,0) = some P625L1732S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,1710,24,0) ∨ k = (625,1710,25,0) ∨ k = (625,1710,26,0) ∨ k = (625,1710,27,0) ∨ k = (625,1717,1,0) ∨ k = (625,1720,4,0) ∨ k = (625,1720,5,0) ∨ k = (625,1723,3,0) ∨ k = (625,1726,1,0) ∨ k = (625,1726,8,0) ∨ k = (625,1726,9,0) ∨ k = (625,1726,10,0) ∨ k = (625,1728,0,0) ∨ k = (625,1728,7,0) ∨ k = (625,1728,8,0) ∨ k = (625,1732,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L1710S24O0.box = b := Option.some.inj (sourceP625L1710S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1710S24O0 p w inside
  · subst k
    have same : P625L1710S25O0.box = b := Option.some.inj (sourceP625L1710S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1710S25O0 p w inside
  · subst k
    have same : P625L1710S26O0.box = b := Option.some.inj (sourceP625L1710S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1710S26O0 p w inside
  · subst k
    have same : P625L1710S27O0.box = b := Option.some.inj (sourceP625L1710S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1710S27O0 p w inside
  · subst k
    have same : P625L1717S1O0.box = b := Option.some.inj (sourceP625L1717S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1717S1O0 p w inside
  · subst k
    have same : P625L1720S4O0.box = b := Option.some.inj (sourceP625L1720S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1720S4O0 p w inside
  · subst k
    have same : P625L1720S5O0.box = b := Option.some.inj (sourceP625L1720S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1720S5O0 p w inside
  · subst k
    have same : P625L1723S3O0.box = b := Option.some.inj (sourceP625L1723S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1723S3O0 p w inside
  · subst k
    have same : P625L1726S1O0.box = b := Option.some.inj (sourceP625L1726S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1726S1O0 p w inside
  · subst k
    have same : P625L1726S8O0.box = b := Option.some.inj (sourceP625L1726S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1726S8O0 p w inside
  · subst k
    have same : P625L1726S9O0.box = b := Option.some.inj (sourceP625L1726S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1726S9O0 p w inside
  · subst k
    have same : P625L1726S10O0.box = b := Option.some.inj (sourceP625L1726S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1726S10O0 p w inside
  · subst k
    have same : P625L1728S0O0.box = b := Option.some.inj (sourceP625L1728S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1728S0O0 p w inside
  · subst k
    have same : P625L1728S7O0.box = b := Option.some.inj (sourceP625L1728S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1728S7O0 p w inside
  · subst k
    have same : P625L1728S8O0.box = b := Option.some.inj (sourceP625L1728S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1728S8O0 p w inside
  · subst k
    have same : P625L1732S1O0.box = b := Option.some.inj (sourceP625L1732S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0007.rowP625L1732S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0007
