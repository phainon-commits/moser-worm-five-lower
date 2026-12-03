import Cloud.Route.Crop.AppliedLinksPart0768Block0183
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0183
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28880,10,0),P768L28880S10O0.box),((768,28880,11,0),P768L28880S11O0.box),((768,28881,12,0),P768L28881S12O0.box),((768,28881,13,0),P768L28881S13O0.box),((768,28883,3,0),P768L28883S3O0.box),((768,28883,6,0),P768L28883S6O0.box),((768,28883,7,0),P768L28883S7O0.box),((768,28883,8,0),P768L28883S8O0.box),((768,28883,9,0),P768L28883S9O0.box),((768,28885,0,0),P768L28885S0O0.box),((768,28885,2,0),P768L28885S2O0.box),((768,28885,3,0),P768L28885S3O0.box),((768,28885,5,0),P768L28885S5O0.box),((768,28885,10,0),P768L28885S10O0.box),((768,28885,12,0),P768L28885S12O0.box),((768,28885,15,0),P768L28885S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28880S10O0 : source (768,28880,10,0) = some P768L28880S10O0.box := by decide +kernel
theorem sourceP768L28880S11O0 : source (768,28880,11,0) = some P768L28880S11O0.box := by decide +kernel
theorem sourceP768L28881S12O0 : source (768,28881,12,0) = some P768L28881S12O0.box := by decide +kernel
theorem sourceP768L28881S13O0 : source (768,28881,13,0) = some P768L28881S13O0.box := by decide +kernel
theorem sourceP768L28883S3O0 : source (768,28883,3,0) = some P768L28883S3O0.box := by decide +kernel
theorem sourceP768L28883S6O0 : source (768,28883,6,0) = some P768L28883S6O0.box := by decide +kernel
theorem sourceP768L28883S7O0 : source (768,28883,7,0) = some P768L28883S7O0.box := by decide +kernel
theorem sourceP768L28883S8O0 : source (768,28883,8,0) = some P768L28883S8O0.box := by decide +kernel
theorem sourceP768L28883S9O0 : source (768,28883,9,0) = some P768L28883S9O0.box := by decide +kernel
theorem sourceP768L28885S0O0 : source (768,28885,0,0) = some P768L28885S0O0.box := by decide +kernel
theorem sourceP768L28885S2O0 : source (768,28885,2,0) = some P768L28885S2O0.box := by decide +kernel
theorem sourceP768L28885S3O0 : source (768,28885,3,0) = some P768L28885S3O0.box := by decide +kernel
theorem sourceP768L28885S5O0 : source (768,28885,5,0) = some P768L28885S5O0.box := by decide +kernel
theorem sourceP768L28885S10O0 : source (768,28885,10,0) = some P768L28885S10O0.box := by decide +kernel
theorem sourceP768L28885S12O0 : source (768,28885,12,0) = some P768L28885S12O0.box := by decide +kernel
theorem sourceP768L28885S15O0 : source (768,28885,15,0) = some P768L28885S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28880,10,0) ∨ k = (768,28880,11,0) ∨ k = (768,28881,12,0) ∨ k = (768,28881,13,0) ∨ k = (768,28883,3,0) ∨ k = (768,28883,6,0) ∨ k = (768,28883,7,0) ∨ k = (768,28883,8,0) ∨ k = (768,28883,9,0) ∨ k = (768,28885,0,0) ∨ k = (768,28885,2,0) ∨ k = (768,28885,3,0) ∨ k = (768,28885,5,0) ∨ k = (768,28885,10,0) ∨ k = (768,28885,12,0) ∨ k = (768,28885,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28880S10O0.box = b := Option.some.inj (sourceP768L28880S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28880S10O0 p w inside
  · subst k
    have same : P768L28880S11O0.box = b := Option.some.inj (sourceP768L28880S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28880S11O0 p w inside
  · subst k
    have same : P768L28881S12O0.box = b := Option.some.inj (sourceP768L28881S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28881S12O0 p w inside
  · subst k
    have same : P768L28881S13O0.box = b := Option.some.inj (sourceP768L28881S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28881S13O0 p w inside
  · subst k
    have same : P768L28883S3O0.box = b := Option.some.inj (sourceP768L28883S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28883S3O0 p w inside
  · subst k
    have same : P768L28883S6O0.box = b := Option.some.inj (sourceP768L28883S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28883S6O0 p w inside
  · subst k
    have same : P768L28883S7O0.box = b := Option.some.inj (sourceP768L28883S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28883S7O0 p w inside
  · subst k
    have same : P768L28883S8O0.box = b := Option.some.inj (sourceP768L28883S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28883S8O0 p w inside
  · subst k
    have same : P768L28883S9O0.box = b := Option.some.inj (sourceP768L28883S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28883S9O0 p w inside
  · subst k
    have same : P768L28885S0O0.box = b := Option.some.inj (sourceP768L28885S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28885S0O0 p w inside
  · subst k
    have same : P768L28885S2O0.box = b := Option.some.inj (sourceP768L28885S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28885S2O0 p w inside
  · subst k
    have same : P768L28885S3O0.box = b := Option.some.inj (sourceP768L28885S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28885S3O0 p w inside
  · subst k
    have same : P768L28885S5O0.box = b := Option.some.inj (sourceP768L28885S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28885S5O0 p w inside
  · subst k
    have same : P768L28885S10O0.box = b := Option.some.inj (sourceP768L28885S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28885S10O0 p w inside
  · subst k
    have same : P768L28885S12O0.box = b := Option.some.inj (sourceP768L28885S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28885S12O0 p w inside
  · subst k
    have same : P768L28885S15O0.box = b := Option.some.inj (sourceP768L28885S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0183.rowP768L28885S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0183
