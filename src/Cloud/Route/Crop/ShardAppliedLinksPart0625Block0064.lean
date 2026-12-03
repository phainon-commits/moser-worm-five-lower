import Cloud.Route.Crop.AppliedLinksPart0625Block0064
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0064
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,10849,0,0),P625L10849S0O0.box),((625,10849,1,0),P625L10849S1O0.box),((625,10849,2,0),P625L10849S2O0.box),((625,10877,0,0),P625L10877S0O0.box),((625,10877,1,0),P625L10877S1O0.box),((625,10933,4,0),P625L10933S4O0.box),((625,10933,5,0),P625L10933S5O0.box),((625,10933,6,0),P625L10933S6O0.box),((625,10934,3,0),P625L10934S3O0.box),((625,10934,4,0),P625L10934S4O0.box),((625,11027,0,0),P625L11027S0O0.box),((625,11027,1,0),P625L11027S1O0.box),((625,11479,0,0),P625L11479S0O0.box),((625,11479,3,0),P625L11479S3O0.box),((625,11524,0,0),P625L11524S0O0.box),((625,11628,0,0),P625L11628S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L10849S0O0 : source (625,10849,0,0) = some P625L10849S0O0.box := by decide +kernel
theorem sourceP625L10849S1O0 : source (625,10849,1,0) = some P625L10849S1O0.box := by decide +kernel
theorem sourceP625L10849S2O0 : source (625,10849,2,0) = some P625L10849S2O0.box := by decide +kernel
theorem sourceP625L10877S0O0 : source (625,10877,0,0) = some P625L10877S0O0.box := by decide +kernel
theorem sourceP625L10877S1O0 : source (625,10877,1,0) = some P625L10877S1O0.box := by decide +kernel
theorem sourceP625L10933S4O0 : source (625,10933,4,0) = some P625L10933S4O0.box := by decide +kernel
theorem sourceP625L10933S5O0 : source (625,10933,5,0) = some P625L10933S5O0.box := by decide +kernel
theorem sourceP625L10933S6O0 : source (625,10933,6,0) = some P625L10933S6O0.box := by decide +kernel
theorem sourceP625L10934S3O0 : source (625,10934,3,0) = some P625L10934S3O0.box := by decide +kernel
theorem sourceP625L10934S4O0 : source (625,10934,4,0) = some P625L10934S4O0.box := by decide +kernel
theorem sourceP625L11027S0O0 : source (625,11027,0,0) = some P625L11027S0O0.box := by decide +kernel
theorem sourceP625L11027S1O0 : source (625,11027,1,0) = some P625L11027S1O0.box := by decide +kernel
theorem sourceP625L11479S0O0 : source (625,11479,0,0) = some P625L11479S0O0.box := by decide +kernel
theorem sourceP625L11479S3O0 : source (625,11479,3,0) = some P625L11479S3O0.box := by decide +kernel
theorem sourceP625L11524S0O0 : source (625,11524,0,0) = some P625L11524S0O0.box := by decide +kernel
theorem sourceP625L11628S0O0 : source (625,11628,0,0) = some P625L11628S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,10849,0,0) ∨ k = (625,10849,1,0) ∨ k = (625,10849,2,0) ∨ k = (625,10877,0,0) ∨ k = (625,10877,1,0) ∨ k = (625,10933,4,0) ∨ k = (625,10933,5,0) ∨ k = (625,10933,6,0) ∨ k = (625,10934,3,0) ∨ k = (625,10934,4,0) ∨ k = (625,11027,0,0) ∨ k = (625,11027,1,0) ∨ k = (625,11479,0,0) ∨ k = (625,11479,3,0) ∨ k = (625,11524,0,0) ∨ k = (625,11628,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L10849S0O0.box = b := Option.some.inj (sourceP625L10849S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L10849S0O0 p w inside
  · subst k
    have same : P625L10849S1O0.box = b := Option.some.inj (sourceP625L10849S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L10849S1O0 p w inside
  · subst k
    have same : P625L10849S2O0.box = b := Option.some.inj (sourceP625L10849S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L10849S2O0 p w inside
  · subst k
    have same : P625L10877S0O0.box = b := Option.some.inj (sourceP625L10877S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L10877S0O0 p w inside
  · subst k
    have same : P625L10877S1O0.box = b := Option.some.inj (sourceP625L10877S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L10877S1O0 p w inside
  · subst k
    have same : P625L10933S4O0.box = b := Option.some.inj (sourceP625L10933S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L10933S4O0 p w inside
  · subst k
    have same : P625L10933S5O0.box = b := Option.some.inj (sourceP625L10933S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L10933S5O0 p w inside
  · subst k
    have same : P625L10933S6O0.box = b := Option.some.inj (sourceP625L10933S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L10933S6O0 p w inside
  · subst k
    have same : P625L10934S3O0.box = b := Option.some.inj (sourceP625L10934S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L10934S3O0 p w inside
  · subst k
    have same : P625L10934S4O0.box = b := Option.some.inj (sourceP625L10934S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L10934S4O0 p w inside
  · subst k
    have same : P625L11027S0O0.box = b := Option.some.inj (sourceP625L11027S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L11027S0O0 p w inside
  · subst k
    have same : P625L11027S1O0.box = b := Option.some.inj (sourceP625L11027S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L11027S1O0 p w inside
  · subst k
    have same : P625L11479S0O0.box = b := Option.some.inj (sourceP625L11479S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L11479S0O0 p w inside
  · subst k
    have same : P625L11479S3O0.box = b := Option.some.inj (sourceP625L11479S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L11479S3O0 p w inside
  · subst k
    have same : P625L11524S0O0.box = b := Option.some.inj (sourceP625L11524S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L11524S0O0 p w inside
  · subst k
    have same : P625L11628S0O0.box = b := Option.some.inj (sourceP625L11628S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0064.rowP625L11628S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0064
