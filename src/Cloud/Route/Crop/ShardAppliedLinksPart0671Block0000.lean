import Cloud.Route.Crop.AppliedLinksPart0671Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0671Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((671,316,0,0),P671L316S0O0.box),((671,322,0,0),P671L322S0O0.box),((671,322,1,0),P671L322S1O0.box),((671,322,2,0),P671L322S2O0.box),((671,322,3,0),P671L322S3O0.box),((671,322,4,0),P671L322S4O0.box),((671,322,5,0),P671L322S5O0.box),((671,328,0,0),P671L328S0O0.box),((671,328,1,0),P671L328S1O0.box),((671,328,2,0),P671L328S2O0.box),((671,328,3,0),P671L328S3O0.box),((671,351,0,0),P671L351S0O0.box),((671,351,1,0),P671L351S1O0.box),((671,351,2,0),P671L351S2O0.box),((671,351,3,0),P671L351S3O0.box),((671,351,4,0),P671L351S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP671L316S0O0 : source (671,316,0,0) = some P671L316S0O0.box := by decide +kernel
theorem sourceP671L322S0O0 : source (671,322,0,0) = some P671L322S0O0.box := by decide +kernel
theorem sourceP671L322S1O0 : source (671,322,1,0) = some P671L322S1O0.box := by decide +kernel
theorem sourceP671L322S2O0 : source (671,322,2,0) = some P671L322S2O0.box := by decide +kernel
theorem sourceP671L322S3O0 : source (671,322,3,0) = some P671L322S3O0.box := by decide +kernel
theorem sourceP671L322S4O0 : source (671,322,4,0) = some P671L322S4O0.box := by decide +kernel
theorem sourceP671L322S5O0 : source (671,322,5,0) = some P671L322S5O0.box := by decide +kernel
theorem sourceP671L328S0O0 : source (671,328,0,0) = some P671L328S0O0.box := by decide +kernel
theorem sourceP671L328S1O0 : source (671,328,1,0) = some P671L328S1O0.box := by decide +kernel
theorem sourceP671L328S2O0 : source (671,328,2,0) = some P671L328S2O0.box := by decide +kernel
theorem sourceP671L328S3O0 : source (671,328,3,0) = some P671L328S3O0.box := by decide +kernel
theorem sourceP671L351S0O0 : source (671,351,0,0) = some P671L351S0O0.box := by decide +kernel
theorem sourceP671L351S1O0 : source (671,351,1,0) = some P671L351S1O0.box := by decide +kernel
theorem sourceP671L351S2O0 : source (671,351,2,0) = some P671L351S2O0.box := by decide +kernel
theorem sourceP671L351S3O0 : source (671,351,3,0) = some P671L351S3O0.box := by decide +kernel
theorem sourceP671L351S4O0 : source (671,351,4,0) = some P671L351S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (671,316,0,0) ∨ k = (671,322,0,0) ∨ k = (671,322,1,0) ∨ k = (671,322,2,0) ∨ k = (671,322,3,0) ∨ k = (671,322,4,0) ∨ k = (671,322,5,0) ∨ k = (671,328,0,0) ∨ k = (671,328,1,0) ∨ k = (671,328,2,0) ∨ k = (671,328,3,0) ∨ k = (671,351,0,0) ∨ k = (671,351,1,0) ∨ k = (671,351,2,0) ∨ k = (671,351,3,0) ∨ k = (671,351,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0671.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P671L316S0O0.box = b := Option.some.inj (sourceP671L316S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L316S0O0 p w inside
  · subst k
    have same : P671L322S0O0.box = b := Option.some.inj (sourceP671L322S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L322S0O0 p w inside
  · subst k
    have same : P671L322S1O0.box = b := Option.some.inj (sourceP671L322S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L322S1O0 p w inside
  · subst k
    have same : P671L322S2O0.box = b := Option.some.inj (sourceP671L322S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L322S2O0 p w inside
  · subst k
    have same : P671L322S3O0.box = b := Option.some.inj (sourceP671L322S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L322S3O0 p w inside
  · subst k
    have same : P671L322S4O0.box = b := Option.some.inj (sourceP671L322S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L322S4O0 p w inside
  · subst k
    have same : P671L322S5O0.box = b := Option.some.inj (sourceP671L322S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L322S5O0 p w inside
  · subst k
    have same : P671L328S0O0.box = b := Option.some.inj (sourceP671L328S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L328S0O0 p w inside
  · subst k
    have same : P671L328S1O0.box = b := Option.some.inj (sourceP671L328S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L328S1O0 p w inside
  · subst k
    have same : P671L328S2O0.box = b := Option.some.inj (sourceP671L328S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L328S2O0 p w inside
  · subst k
    have same : P671L328S3O0.box = b := Option.some.inj (sourceP671L328S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L328S3O0 p w inside
  · subst k
    have same : P671L351S0O0.box = b := Option.some.inj (sourceP671L351S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L351S0O0 p w inside
  · subst k
    have same : P671L351S1O0.box = b := Option.some.inj (sourceP671L351S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L351S1O0 p w inside
  · subst k
    have same : P671L351S2O0.box = b := Option.some.inj (sourceP671L351S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L351S2O0 p w inside
  · subst k
    have same : P671L351S3O0.box = b := Option.some.inj (sourceP671L351S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L351S3O0 p w inside
  · subst k
    have same : P671L351S4O0.box = b := Option.some.inj (sourceP671L351S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0000.rowP671L351S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0671Block0000
