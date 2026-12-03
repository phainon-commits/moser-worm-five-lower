import Cloud.Route.Crop.AppliedLinksPart0627Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0627Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((627,190,1,0),P627L190S1O0.box),((627,259,1,0),P627L259S1O0.box),((627,372,0,0),P627L372S0O0.box),((627,392,0,0),P627L392S0O0.box),((627,392,1,0),P627L392S1O0.box),((627,474,1,0),P627L474S1O0.box),((627,477,0,0),P627L477S0O0.box),((627,477,2,0),P627L477S2O0.box),((627,477,3,0),P627L477S3O0.box),((627,477,4,0),P627L477S4O0.box),((627,490,0,0),P627L490S0O0.box),((627,490,4,0),P627L490S4O0.box),((627,490,5,0),P627L490S5O0.box),((627,769,0,0),P627L769S0O0.box),((627,769,3,0),P627L769S3O0.box),((627,769,4,0),P627L769S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP627L190S1O0 : source (627,190,1,0) = some P627L190S1O0.box := by decide +kernel
theorem sourceP627L259S1O0 : source (627,259,1,0) = some P627L259S1O0.box := by decide +kernel
theorem sourceP627L372S0O0 : source (627,372,0,0) = some P627L372S0O0.box := by decide +kernel
theorem sourceP627L392S0O0 : source (627,392,0,0) = some P627L392S0O0.box := by decide +kernel
theorem sourceP627L392S1O0 : source (627,392,1,0) = some P627L392S1O0.box := by decide +kernel
theorem sourceP627L474S1O0 : source (627,474,1,0) = some P627L474S1O0.box := by decide +kernel
theorem sourceP627L477S0O0 : source (627,477,0,0) = some P627L477S0O0.box := by decide +kernel
theorem sourceP627L477S2O0 : source (627,477,2,0) = some P627L477S2O0.box := by decide +kernel
theorem sourceP627L477S3O0 : source (627,477,3,0) = some P627L477S3O0.box := by decide +kernel
theorem sourceP627L477S4O0 : source (627,477,4,0) = some P627L477S4O0.box := by decide +kernel
theorem sourceP627L490S0O0 : source (627,490,0,0) = some P627L490S0O0.box := by decide +kernel
theorem sourceP627L490S4O0 : source (627,490,4,0) = some P627L490S4O0.box := by decide +kernel
theorem sourceP627L490S5O0 : source (627,490,5,0) = some P627L490S5O0.box := by decide +kernel
theorem sourceP627L769S0O0 : source (627,769,0,0) = some P627L769S0O0.box := by decide +kernel
theorem sourceP627L769S3O0 : source (627,769,3,0) = some P627L769S3O0.box := by decide +kernel
theorem sourceP627L769S4O0 : source (627,769,4,0) = some P627L769S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (627,190,1,0) ∨ k = (627,259,1,0) ∨ k = (627,372,0,0) ∨ k = (627,392,0,0) ∨ k = (627,392,1,0) ∨ k = (627,474,1,0) ∨ k = (627,477,0,0) ∨ k = (627,477,2,0) ∨ k = (627,477,3,0) ∨ k = (627,477,4,0) ∨ k = (627,490,0,0) ∨ k = (627,490,4,0) ∨ k = (627,490,5,0) ∨ k = (627,769,0,0) ∨ k = (627,769,3,0) ∨ k = (627,769,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0627.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P627L190S1O0.box = b := Option.some.inj (sourceP627L190S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L190S1O0 p w inside
  · subst k
    have same : P627L259S1O0.box = b := Option.some.inj (sourceP627L259S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L259S1O0 p w inside
  · subst k
    have same : P627L372S0O0.box = b := Option.some.inj (sourceP627L372S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L372S0O0 p w inside
  · subst k
    have same : P627L392S0O0.box = b := Option.some.inj (sourceP627L392S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L392S0O0 p w inside
  · subst k
    have same : P627L392S1O0.box = b := Option.some.inj (sourceP627L392S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L392S1O0 p w inside
  · subst k
    have same : P627L474S1O0.box = b := Option.some.inj (sourceP627L474S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L474S1O0 p w inside
  · subst k
    have same : P627L477S0O0.box = b := Option.some.inj (sourceP627L477S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L477S0O0 p w inside
  · subst k
    have same : P627L477S2O0.box = b := Option.some.inj (sourceP627L477S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L477S2O0 p w inside
  · subst k
    have same : P627L477S3O0.box = b := Option.some.inj (sourceP627L477S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L477S3O0 p w inside
  · subst k
    have same : P627L477S4O0.box = b := Option.some.inj (sourceP627L477S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L477S4O0 p w inside
  · subst k
    have same : P627L490S0O0.box = b := Option.some.inj (sourceP627L490S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L490S0O0 p w inside
  · subst k
    have same : P627L490S4O0.box = b := Option.some.inj (sourceP627L490S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L490S4O0 p w inside
  · subst k
    have same : P627L490S5O0.box = b := Option.some.inj (sourceP627L490S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L490S5O0 p w inside
  · subst k
    have same : P627L769S0O0.box = b := Option.some.inj (sourceP627L769S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L769S0O0 p w inside
  · subst k
    have same : P627L769S3O0.box = b := Option.some.inj (sourceP627L769S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L769S3O0 p w inside
  · subst k
    have same : P627L769S4O0.box = b := Option.some.inj (sourceP627L769S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0000.rowP627L769S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0627Block0000
