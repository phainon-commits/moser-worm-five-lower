import Cloud.Route.Crop.AppliedLinksPart0768Block0166
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0166
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28388,3,0),P768L28388S3O0.box),((768,28388,4,0),P768L28388S4O0.box),((768,28400,3,0),P768L28400S3O0.box),((768,28401,8,0),P768L28401S8O0.box),((768,28401,9,0),P768L28401S9O0.box),((768,28401,10,0),P768L28401S10O0.box),((768,28401,11,0),P768L28401S11O0.box),((768,28403,4,0),P768L28403S4O0.box),((768,28403,13,0),P768L28403S13O0.box),((768,28403,14,0),P768L28403S14O0.box),((768,28406,3,0),P768L28406S3O0.box),((768,28406,4,0),P768L28406S4O0.box),((768,28406,5,0),P768L28406S5O0.box),((768,28409,3,0),P768L28409S3O0.box),((768,28409,11,0),P768L28409S11O0.box),((768,28409,12,0),P768L28409S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28388S3O0 : source (768,28388,3,0) = some P768L28388S3O0.box := by decide +kernel
theorem sourceP768L28388S4O0 : source (768,28388,4,0) = some P768L28388S4O0.box := by decide +kernel
theorem sourceP768L28400S3O0 : source (768,28400,3,0) = some P768L28400S3O0.box := by decide +kernel
theorem sourceP768L28401S8O0 : source (768,28401,8,0) = some P768L28401S8O0.box := by decide +kernel
theorem sourceP768L28401S9O0 : source (768,28401,9,0) = some P768L28401S9O0.box := by decide +kernel
theorem sourceP768L28401S10O0 : source (768,28401,10,0) = some P768L28401S10O0.box := by decide +kernel
theorem sourceP768L28401S11O0 : source (768,28401,11,0) = some P768L28401S11O0.box := by decide +kernel
theorem sourceP768L28403S4O0 : source (768,28403,4,0) = some P768L28403S4O0.box := by decide +kernel
theorem sourceP768L28403S13O0 : source (768,28403,13,0) = some P768L28403S13O0.box := by decide +kernel
theorem sourceP768L28403S14O0 : source (768,28403,14,0) = some P768L28403S14O0.box := by decide +kernel
theorem sourceP768L28406S3O0 : source (768,28406,3,0) = some P768L28406S3O0.box := by decide +kernel
theorem sourceP768L28406S4O0 : source (768,28406,4,0) = some P768L28406S4O0.box := by decide +kernel
theorem sourceP768L28406S5O0 : source (768,28406,5,0) = some P768L28406S5O0.box := by decide +kernel
theorem sourceP768L28409S3O0 : source (768,28409,3,0) = some P768L28409S3O0.box := by decide +kernel
theorem sourceP768L28409S11O0 : source (768,28409,11,0) = some P768L28409S11O0.box := by decide +kernel
theorem sourceP768L28409S12O0 : source (768,28409,12,0) = some P768L28409S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28388,3,0) ∨ k = (768,28388,4,0) ∨ k = (768,28400,3,0) ∨ k = (768,28401,8,0) ∨ k = (768,28401,9,0) ∨ k = (768,28401,10,0) ∨ k = (768,28401,11,0) ∨ k = (768,28403,4,0) ∨ k = (768,28403,13,0) ∨ k = (768,28403,14,0) ∨ k = (768,28406,3,0) ∨ k = (768,28406,4,0) ∨ k = (768,28406,5,0) ∨ k = (768,28409,3,0) ∨ k = (768,28409,11,0) ∨ k = (768,28409,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28388S3O0.box = b := Option.some.inj (sourceP768L28388S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28388S3O0 p w inside
  · subst k
    have same : P768L28388S4O0.box = b := Option.some.inj (sourceP768L28388S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28388S4O0 p w inside
  · subst k
    have same : P768L28400S3O0.box = b := Option.some.inj (sourceP768L28400S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28400S3O0 p w inside
  · subst k
    have same : P768L28401S8O0.box = b := Option.some.inj (sourceP768L28401S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28401S8O0 p w inside
  · subst k
    have same : P768L28401S9O0.box = b := Option.some.inj (sourceP768L28401S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28401S9O0 p w inside
  · subst k
    have same : P768L28401S10O0.box = b := Option.some.inj (sourceP768L28401S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28401S10O0 p w inside
  · subst k
    have same : P768L28401S11O0.box = b := Option.some.inj (sourceP768L28401S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28401S11O0 p w inside
  · subst k
    have same : P768L28403S4O0.box = b := Option.some.inj (sourceP768L28403S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28403S4O0 p w inside
  · subst k
    have same : P768L28403S13O0.box = b := Option.some.inj (sourceP768L28403S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28403S13O0 p w inside
  · subst k
    have same : P768L28403S14O0.box = b := Option.some.inj (sourceP768L28403S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28403S14O0 p w inside
  · subst k
    have same : P768L28406S3O0.box = b := Option.some.inj (sourceP768L28406S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28406S3O0 p w inside
  · subst k
    have same : P768L28406S4O0.box = b := Option.some.inj (sourceP768L28406S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28406S4O0 p w inside
  · subst k
    have same : P768L28406S5O0.box = b := Option.some.inj (sourceP768L28406S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28406S5O0 p w inside
  · subst k
    have same : P768L28409S3O0.box = b := Option.some.inj (sourceP768L28409S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28409S3O0 p w inside
  · subst k
    have same : P768L28409S11O0.box = b := Option.some.inj (sourceP768L28409S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28409S11O0 p w inside
  · subst k
    have same : P768L28409S12O0.box = b := Option.some.inj (sourceP768L28409S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0166.rowP768L28409S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0166
