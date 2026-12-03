import Cloud.Route.Crop.AppliedLinksPart0625Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,1792,1,0),P625L1792S1O0.box),((625,1797,0,0),P625L1797S0O0.box),((625,1797,1,0),P625L1797S1O0.box),((625,1797,2,0),P625L1797S2O0.box),((625,1797,4,0),P625L1797S4O0.box),((625,1797,8,0),P625L1797S8O0.box),((625,1798,1,0),P625L1798S1O0.box),((625,1799,0,0),P625L1799S0O0.box),((625,1823,3,0),P625L1823S3O0.box),((625,1829,0,0),P625L1829S0O0.box),((625,1829,1,0),P625L1829S1O0.box),((625,1843,1,0),P625L1843S1O0.box),((625,1843,2,0),P625L1843S2O0.box),((625,1843,4,0),P625L1843S4O0.box),((625,1843,5,0),P625L1843S5O0.box),((625,1843,8,0),P625L1843S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L1792S1O0 : source (625,1792,1,0) = some P625L1792S1O0.box := by decide +kernel
theorem sourceP625L1797S0O0 : source (625,1797,0,0) = some P625L1797S0O0.box := by decide +kernel
theorem sourceP625L1797S1O0 : source (625,1797,1,0) = some P625L1797S1O0.box := by decide +kernel
theorem sourceP625L1797S2O0 : source (625,1797,2,0) = some P625L1797S2O0.box := by decide +kernel
theorem sourceP625L1797S4O0 : source (625,1797,4,0) = some P625L1797S4O0.box := by decide +kernel
theorem sourceP625L1797S8O0 : source (625,1797,8,0) = some P625L1797S8O0.box := by decide +kernel
theorem sourceP625L1798S1O0 : source (625,1798,1,0) = some P625L1798S1O0.box := by decide +kernel
theorem sourceP625L1799S0O0 : source (625,1799,0,0) = some P625L1799S0O0.box := by decide +kernel
theorem sourceP625L1823S3O0 : source (625,1823,3,0) = some P625L1823S3O0.box := by decide +kernel
theorem sourceP625L1829S0O0 : source (625,1829,0,0) = some P625L1829S0O0.box := by decide +kernel
theorem sourceP625L1829S1O0 : source (625,1829,1,0) = some P625L1829S1O0.box := by decide +kernel
theorem sourceP625L1843S1O0 : source (625,1843,1,0) = some P625L1843S1O0.box := by decide +kernel
theorem sourceP625L1843S2O0 : source (625,1843,2,0) = some P625L1843S2O0.box := by decide +kernel
theorem sourceP625L1843S4O0 : source (625,1843,4,0) = some P625L1843S4O0.box := by decide +kernel
theorem sourceP625L1843S5O0 : source (625,1843,5,0) = some P625L1843S5O0.box := by decide +kernel
theorem sourceP625L1843S8O0 : source (625,1843,8,0) = some P625L1843S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,1792,1,0) ∨ k = (625,1797,0,0) ∨ k = (625,1797,1,0) ∨ k = (625,1797,2,0) ∨ k = (625,1797,4,0) ∨ k = (625,1797,8,0) ∨ k = (625,1798,1,0) ∨ k = (625,1799,0,0) ∨ k = (625,1823,3,0) ∨ k = (625,1829,0,0) ∨ k = (625,1829,1,0) ∨ k = (625,1843,1,0) ∨ k = (625,1843,2,0) ∨ k = (625,1843,4,0) ∨ k = (625,1843,5,0) ∨ k = (625,1843,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L1792S1O0.box = b := Option.some.inj (sourceP625L1792S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1792S1O0 p w inside
  · subst k
    have same : P625L1797S0O0.box = b := Option.some.inj (sourceP625L1797S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1797S0O0 p w inside
  · subst k
    have same : P625L1797S1O0.box = b := Option.some.inj (sourceP625L1797S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1797S1O0 p w inside
  · subst k
    have same : P625L1797S2O0.box = b := Option.some.inj (sourceP625L1797S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1797S2O0 p w inside
  · subst k
    have same : P625L1797S4O0.box = b := Option.some.inj (sourceP625L1797S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1797S4O0 p w inside
  · subst k
    have same : P625L1797S8O0.box = b := Option.some.inj (sourceP625L1797S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1797S8O0 p w inside
  · subst k
    have same : P625L1798S1O0.box = b := Option.some.inj (sourceP625L1798S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1798S1O0 p w inside
  · subst k
    have same : P625L1799S0O0.box = b := Option.some.inj (sourceP625L1799S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1799S0O0 p w inside
  · subst k
    have same : P625L1823S3O0.box = b := Option.some.inj (sourceP625L1823S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1823S3O0 p w inside
  · subst k
    have same : P625L1829S0O0.box = b := Option.some.inj (sourceP625L1829S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1829S0O0 p w inside
  · subst k
    have same : P625L1829S1O0.box = b := Option.some.inj (sourceP625L1829S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1829S1O0 p w inside
  · subst k
    have same : P625L1843S1O0.box = b := Option.some.inj (sourceP625L1843S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1843S1O0 p w inside
  · subst k
    have same : P625L1843S2O0.box = b := Option.some.inj (sourceP625L1843S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1843S2O0 p w inside
  · subst k
    have same : P625L1843S4O0.box = b := Option.some.inj (sourceP625L1843S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1843S4O0 p w inside
  · subst k
    have same : P625L1843S5O0.box = b := Option.some.inj (sourceP625L1843S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1843S5O0 p w inside
  · subst k
    have same : P625L1843S8O0.box = b := Option.some.inj (sourceP625L1843S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0009.rowP625L1843S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0009
