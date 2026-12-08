import Cloud.Route.Crop.AppliedLinksPart0625Block0025
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,4674,2,0),P625L4674S2O0.box),((625,4674,3,0),P625L4674S3O0.box),((625,4679,1,0),P625L4679S1O0.box),((625,4680,0,0),P625L4680S0O0.box),((625,4680,1,0),P625L4680S1O0.box),((625,4680,2,0),P625L4680S2O0.box),((625,4683,0,0),P625L4683S0O0.box),((625,4683,1,0),P625L4683S1O0.box),((625,4739,0,0),P625L4739S0O0.box),((625,4876,1,0),P625L4876S1O0.box),((625,4876,3,0),P625L4876S3O0.box),((625,4876,4,0),P625L4876S4O0.box),((625,4876,9,0),P625L4876S9O0.box),((625,4876,12,0),P625L4876S12O0.box),((625,4876,13,0),P625L4876S13O0.box),((625,4876,14,0),P625L4876S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L4674S2O0 : source (625,4674,2,0) = some P625L4674S2O0.box := by decide +kernel
theorem sourceP625L4674S3O0 : source (625,4674,3,0) = some P625L4674S3O0.box := by decide +kernel
theorem sourceP625L4679S1O0 : source (625,4679,1,0) = some P625L4679S1O0.box := by decide +kernel
theorem sourceP625L4680S0O0 : source (625,4680,0,0) = some P625L4680S0O0.box := by decide +kernel
theorem sourceP625L4680S1O0 : source (625,4680,1,0) = some P625L4680S1O0.box := by decide +kernel
theorem sourceP625L4680S2O0 : source (625,4680,2,0) = some P625L4680S2O0.box := by decide +kernel
theorem sourceP625L4683S0O0 : source (625,4683,0,0) = some P625L4683S0O0.box := by decide +kernel
theorem sourceP625L4683S1O0 : source (625,4683,1,0) = some P625L4683S1O0.box := by decide +kernel
theorem sourceP625L4739S0O0 : source (625,4739,0,0) = some P625L4739S0O0.box := by decide +kernel
theorem sourceP625L4876S1O0 : source (625,4876,1,0) = some P625L4876S1O0.box := by decide +kernel
theorem sourceP625L4876S3O0 : source (625,4876,3,0) = some P625L4876S3O0.box := by decide +kernel
theorem sourceP625L4876S4O0 : source (625,4876,4,0) = some P625L4876S4O0.box := by decide +kernel
theorem sourceP625L4876S9O0 : source (625,4876,9,0) = some P625L4876S9O0.box := by decide +kernel
theorem sourceP625L4876S12O0 : source (625,4876,12,0) = some P625L4876S12O0.box := by decide +kernel
theorem sourceP625L4876S13O0 : source (625,4876,13,0) = some P625L4876S13O0.box := by decide +kernel
theorem sourceP625L4876S14O0 : source (625,4876,14,0) = some P625L4876S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,4674,2,0) ∨ k = (625,4674,3,0) ∨ k = (625,4679,1,0) ∨ k = (625,4680,0,0) ∨ k = (625,4680,1,0) ∨ k = (625,4680,2,0) ∨ k = (625,4683,0,0) ∨ k = (625,4683,1,0) ∨ k = (625,4739,0,0) ∨ k = (625,4876,1,0) ∨ k = (625,4876,3,0) ∨ k = (625,4876,4,0) ∨ k = (625,4876,9,0) ∨ k = (625,4876,12,0) ∨ k = (625,4876,13,0) ∨ k = (625,4876,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L4674S2O0.box = b := Option.some.inj (sourceP625L4674S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4674S2O0 p w inside
  · subst k
    have same : P625L4674S3O0.box = b := Option.some.inj (sourceP625L4674S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4674S3O0 p w inside
  · subst k
    have same : P625L4679S1O0.box = b := Option.some.inj (sourceP625L4679S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4679S1O0 p w inside
  · subst k
    have same : P625L4680S0O0.box = b := Option.some.inj (sourceP625L4680S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4680S0O0 p w inside
  · subst k
    have same : P625L4680S1O0.box = b := Option.some.inj (sourceP625L4680S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4680S1O0 p w inside
  · subst k
    have same : P625L4680S2O0.box = b := Option.some.inj (sourceP625L4680S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4680S2O0 p w inside
  · subst k
    have same : P625L4683S0O0.box = b := Option.some.inj (sourceP625L4683S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4683S0O0 p w inside
  · subst k
    have same : P625L4683S1O0.box = b := Option.some.inj (sourceP625L4683S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4683S1O0 p w inside
  · subst k
    have same : P625L4739S0O0.box = b := Option.some.inj (sourceP625L4739S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4739S0O0 p w inside
  · subst k
    have same : P625L4876S1O0.box = b := Option.some.inj (sourceP625L4876S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4876S1O0 p w inside
  · subst k
    have same : P625L4876S3O0.box = b := Option.some.inj (sourceP625L4876S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4876S3O0 p w inside
  · subst k
    have same : P625L4876S4O0.box = b := Option.some.inj (sourceP625L4876S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4876S4O0 p w inside
  · subst k
    have same : P625L4876S9O0.box = b := Option.some.inj (sourceP625L4876S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4876S9O0 p w inside
  · subst k
    have same : P625L4876S12O0.box = b := Option.some.inj (sourceP625L4876S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4876S12O0 p w inside
  · subst k
    have same : P625L4876S13O0.box = b := Option.some.inj (sourceP625L4876S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4876S13O0 p w inside
  · subst k
    have same : P625L4876S14O0.box = b := Option.some.inj (sourceP625L4876S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0025.rowP625L4876S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0025
