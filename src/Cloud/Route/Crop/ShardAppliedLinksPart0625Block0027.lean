import Cloud.Route.Crop.AppliedLinksPart0625Block0027
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,4943,0,0),P625L4943S0O0.box),((625,4965,0,0),P625L4965S0O0.box),((625,4965,5,0),P625L4965S5O0.box),((625,4966,3,0),P625L4966S3O0.box),((625,4966,4,0),P625L4966S4O0.box),((625,4979,2,0),P625L4979S2O0.box),((625,4979,3,0),P625L4979S3O0.box),((625,4979,4,0),P625L4979S4O0.box),((625,4979,8,0),P625L4979S8O0.box),((625,4979,9,0),P625L4979S9O0.box),((625,4979,10,0),P625L4979S10O0.box),((625,4984,0,0),P625L4984S0O0.box),((625,4984,1,0),P625L4984S1O0.box),((625,4984,2,0),P625L4984S2O0.box),((625,4984,9,0),P625L4984S9O0.box),((625,4984,12,0),P625L4984S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L4943S0O0 : source (625,4943,0,0) = some P625L4943S0O0.box := by decide +kernel
theorem sourceP625L4965S0O0 : source (625,4965,0,0) = some P625L4965S0O0.box := by decide +kernel
theorem sourceP625L4965S5O0 : source (625,4965,5,0) = some P625L4965S5O0.box := by decide +kernel
theorem sourceP625L4966S3O0 : source (625,4966,3,0) = some P625L4966S3O0.box := by decide +kernel
theorem sourceP625L4966S4O0 : source (625,4966,4,0) = some P625L4966S4O0.box := by decide +kernel
theorem sourceP625L4979S2O0 : source (625,4979,2,0) = some P625L4979S2O0.box := by decide +kernel
theorem sourceP625L4979S3O0 : source (625,4979,3,0) = some P625L4979S3O0.box := by decide +kernel
theorem sourceP625L4979S4O0 : source (625,4979,4,0) = some P625L4979S4O0.box := by decide +kernel
theorem sourceP625L4979S8O0 : source (625,4979,8,0) = some P625L4979S8O0.box := by decide +kernel
theorem sourceP625L4979S9O0 : source (625,4979,9,0) = some P625L4979S9O0.box := by decide +kernel
theorem sourceP625L4979S10O0 : source (625,4979,10,0) = some P625L4979S10O0.box := by decide +kernel
theorem sourceP625L4984S0O0 : source (625,4984,0,0) = some P625L4984S0O0.box := by decide +kernel
theorem sourceP625L4984S1O0 : source (625,4984,1,0) = some P625L4984S1O0.box := by decide +kernel
theorem sourceP625L4984S2O0 : source (625,4984,2,0) = some P625L4984S2O0.box := by decide +kernel
theorem sourceP625L4984S9O0 : source (625,4984,9,0) = some P625L4984S9O0.box := by decide +kernel
theorem sourceP625L4984S12O0 : source (625,4984,12,0) = some P625L4984S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,4943,0,0) ∨ k = (625,4965,0,0) ∨ k = (625,4965,5,0) ∨ k = (625,4966,3,0) ∨ k = (625,4966,4,0) ∨ k = (625,4979,2,0) ∨ k = (625,4979,3,0) ∨ k = (625,4979,4,0) ∨ k = (625,4979,8,0) ∨ k = (625,4979,9,0) ∨ k = (625,4979,10,0) ∨ k = (625,4984,0,0) ∨ k = (625,4984,1,0) ∨ k = (625,4984,2,0) ∨ k = (625,4984,9,0) ∨ k = (625,4984,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L4943S0O0.box = b := Option.some.inj (sourceP625L4943S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4943S0O0 p w inside
  · subst k
    have same : P625L4965S0O0.box = b := Option.some.inj (sourceP625L4965S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4965S0O0 p w inside
  · subst k
    have same : P625L4965S5O0.box = b := Option.some.inj (sourceP625L4965S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4965S5O0 p w inside
  · subst k
    have same : P625L4966S3O0.box = b := Option.some.inj (sourceP625L4966S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4966S3O0 p w inside
  · subst k
    have same : P625L4966S4O0.box = b := Option.some.inj (sourceP625L4966S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4966S4O0 p w inside
  · subst k
    have same : P625L4979S2O0.box = b := Option.some.inj (sourceP625L4979S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4979S2O0 p w inside
  · subst k
    have same : P625L4979S3O0.box = b := Option.some.inj (sourceP625L4979S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4979S3O0 p w inside
  · subst k
    have same : P625L4979S4O0.box = b := Option.some.inj (sourceP625L4979S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4979S4O0 p w inside
  · subst k
    have same : P625L4979S8O0.box = b := Option.some.inj (sourceP625L4979S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4979S8O0 p w inside
  · subst k
    have same : P625L4979S9O0.box = b := Option.some.inj (sourceP625L4979S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4979S9O0 p w inside
  · subst k
    have same : P625L4979S10O0.box = b := Option.some.inj (sourceP625L4979S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4979S10O0 p w inside
  · subst k
    have same : P625L4984S0O0.box = b := Option.some.inj (sourceP625L4984S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4984S0O0 p w inside
  · subst k
    have same : P625L4984S1O0.box = b := Option.some.inj (sourceP625L4984S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4984S1O0 p w inside
  · subst k
    have same : P625L4984S2O0.box = b := Option.some.inj (sourceP625L4984S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4984S2O0 p w inside
  · subst k
    have same : P625L4984S9O0.box = b := Option.some.inj (sourceP625L4984S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4984S9O0 p w inside
  · subst k
    have same : P625L4984S12O0.box = b := Option.some.inj (sourceP625L4984S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0027.rowP625L4984S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0027
