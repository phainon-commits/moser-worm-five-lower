import Cloud.Route.Crop.AppliedLinksPart0262Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0262Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((262,96,1,0),P262L96S1O0.box),((262,101,0,0),P262L101S0O0.box),((262,101,5,0),P262L101S5O0.box),((262,101,8,0),P262L101S8O0.box),((262,121,1,0),P262L121S1O0.box),((262,122,0,0),P262L122S0O0.box),((262,122,1,0),P262L122S1O0.box),((262,122,2,0),P262L122S2O0.box),((262,122,3,0),P262L122S3O0.box),((262,122,4,0),P262L122S4O0.box),((262,127,0,0),P262L127S0O0.box),((262,127,3,0),P262L127S3O0.box),((262,127,4,0),P262L127S4O0.box),((262,129,0,0),P262L129S0O0.box),((262,129,1,0),P262L129S1O0.box),((262,132,0,0),P262L132S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP262L96S1O0 : source (262,96,1,0) = some P262L96S1O0.box := by decide +kernel
theorem sourceP262L101S0O0 : source (262,101,0,0) = some P262L101S0O0.box := by decide +kernel
theorem sourceP262L101S5O0 : source (262,101,5,0) = some P262L101S5O0.box := by decide +kernel
theorem sourceP262L101S8O0 : source (262,101,8,0) = some P262L101S8O0.box := by decide +kernel
theorem sourceP262L121S1O0 : source (262,121,1,0) = some P262L121S1O0.box := by decide +kernel
theorem sourceP262L122S0O0 : source (262,122,0,0) = some P262L122S0O0.box := by decide +kernel
theorem sourceP262L122S1O0 : source (262,122,1,0) = some P262L122S1O0.box := by decide +kernel
theorem sourceP262L122S2O0 : source (262,122,2,0) = some P262L122S2O0.box := by decide +kernel
theorem sourceP262L122S3O0 : source (262,122,3,0) = some P262L122S3O0.box := by decide +kernel
theorem sourceP262L122S4O0 : source (262,122,4,0) = some P262L122S4O0.box := by decide +kernel
theorem sourceP262L127S0O0 : source (262,127,0,0) = some P262L127S0O0.box := by decide +kernel
theorem sourceP262L127S3O0 : source (262,127,3,0) = some P262L127S3O0.box := by decide +kernel
theorem sourceP262L127S4O0 : source (262,127,4,0) = some P262L127S4O0.box := by decide +kernel
theorem sourceP262L129S0O0 : source (262,129,0,0) = some P262L129S0O0.box := by decide +kernel
theorem sourceP262L129S1O0 : source (262,129,1,0) = some P262L129S1O0.box := by decide +kernel
theorem sourceP262L132S0O0 : source (262,132,0,0) = some P262L132S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (262,96,1,0) ∨ k = (262,101,0,0) ∨ k = (262,101,5,0) ∨ k = (262,101,8,0) ∨ k = (262,121,1,0) ∨ k = (262,122,0,0) ∨ k = (262,122,1,0) ∨ k = (262,122,2,0) ∨ k = (262,122,3,0) ∨ k = (262,122,4,0) ∨ k = (262,127,0,0) ∨ k = (262,127,3,0) ∨ k = (262,127,4,0) ∨ k = (262,129,0,0) ∨ k = (262,129,1,0) ∨ k = (262,132,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0262.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P262L96S1O0.box = b := Option.some.inj (sourceP262L96S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L96S1O0 p w inside
  · subst k
    have same : P262L101S0O0.box = b := Option.some.inj (sourceP262L101S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L101S0O0 p w inside
  · subst k
    have same : P262L101S5O0.box = b := Option.some.inj (sourceP262L101S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L101S5O0 p w inside
  · subst k
    have same : P262L101S8O0.box = b := Option.some.inj (sourceP262L101S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L101S8O0 p w inside
  · subst k
    have same : P262L121S1O0.box = b := Option.some.inj (sourceP262L121S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L121S1O0 p w inside
  · subst k
    have same : P262L122S0O0.box = b := Option.some.inj (sourceP262L122S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L122S0O0 p w inside
  · subst k
    have same : P262L122S1O0.box = b := Option.some.inj (sourceP262L122S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L122S1O0 p w inside
  · subst k
    have same : P262L122S2O0.box = b := Option.some.inj (sourceP262L122S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L122S2O0 p w inside
  · subst k
    have same : P262L122S3O0.box = b := Option.some.inj (sourceP262L122S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L122S3O0 p w inside
  · subst k
    have same : P262L122S4O0.box = b := Option.some.inj (sourceP262L122S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L122S4O0 p w inside
  · subst k
    have same : P262L127S0O0.box = b := Option.some.inj (sourceP262L127S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L127S0O0 p w inside
  · subst k
    have same : P262L127S3O0.box = b := Option.some.inj (sourceP262L127S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L127S3O0 p w inside
  · subst k
    have same : P262L127S4O0.box = b := Option.some.inj (sourceP262L127S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L127S4O0 p w inside
  · subst k
    have same : P262L129S0O0.box = b := Option.some.inj (sourceP262L129S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L129S0O0 p w inside
  · subst k
    have same : P262L129S1O0.box = b := Option.some.inj (sourceP262L129S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L129S1O0 p w inside
  · subst k
    have same : P262L132S0O0.box = b := Option.some.inj (sourceP262L132S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0000.rowP262L132S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0262Block0000
