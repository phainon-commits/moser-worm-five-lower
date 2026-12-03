import Cloud.Route.Crop.AppliedLinksPart0258Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0258Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((258,247,3,0),P258L247S3O0.box),((258,330,0,0),P258L330S0O0.box),((258,330,1,0),P258L330S1O0.box),((258,330,2,0),P258L330S2O0.box),((258,330,3,0),P258L330S3O0.box),((258,330,4,0),P258L330S4O0.box),((258,404,0,0),P258L404S0O0.box),((258,404,1,0),P258L404S1O0.box),((258,404,2,0),P258L404S2O0.box),((258,404,4,0),P258L404S4O0.box),((258,404,8,0),P258L404S8O0.box),((258,404,10,0),P258L404S10O0.box),((258,418,0,0),P258L418S0O0.box),((258,418,1,0),P258L418S1O0.box),((258,418,2,0),P258L418S2O0.box),((258,421,0,0),P258L421S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP258L247S3O0 : source (258,247,3,0) = some P258L247S3O0.box := by decide +kernel
theorem sourceP258L330S0O0 : source (258,330,0,0) = some P258L330S0O0.box := by decide +kernel
theorem sourceP258L330S1O0 : source (258,330,1,0) = some P258L330S1O0.box := by decide +kernel
theorem sourceP258L330S2O0 : source (258,330,2,0) = some P258L330S2O0.box := by decide +kernel
theorem sourceP258L330S3O0 : source (258,330,3,0) = some P258L330S3O0.box := by decide +kernel
theorem sourceP258L330S4O0 : source (258,330,4,0) = some P258L330S4O0.box := by decide +kernel
theorem sourceP258L404S0O0 : source (258,404,0,0) = some P258L404S0O0.box := by decide +kernel
theorem sourceP258L404S1O0 : source (258,404,1,0) = some P258L404S1O0.box := by decide +kernel
theorem sourceP258L404S2O0 : source (258,404,2,0) = some P258L404S2O0.box := by decide +kernel
theorem sourceP258L404S4O0 : source (258,404,4,0) = some P258L404S4O0.box := by decide +kernel
theorem sourceP258L404S8O0 : source (258,404,8,0) = some P258L404S8O0.box := by decide +kernel
theorem sourceP258L404S10O0 : source (258,404,10,0) = some P258L404S10O0.box := by decide +kernel
theorem sourceP258L418S0O0 : source (258,418,0,0) = some P258L418S0O0.box := by decide +kernel
theorem sourceP258L418S1O0 : source (258,418,1,0) = some P258L418S1O0.box := by decide +kernel
theorem sourceP258L418S2O0 : source (258,418,2,0) = some P258L418S2O0.box := by decide +kernel
theorem sourceP258L421S0O0 : source (258,421,0,0) = some P258L421S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (258,247,3,0) ∨ k = (258,330,0,0) ∨ k = (258,330,1,0) ∨ k = (258,330,2,0) ∨ k = (258,330,3,0) ∨ k = (258,330,4,0) ∨ k = (258,404,0,0) ∨ k = (258,404,1,0) ∨ k = (258,404,2,0) ∨ k = (258,404,4,0) ∨ k = (258,404,8,0) ∨ k = (258,404,10,0) ∨ k = (258,418,0,0) ∨ k = (258,418,1,0) ∨ k = (258,418,2,0) ∨ k = (258,421,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0258.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P258L247S3O0.box = b := Option.some.inj (sourceP258L247S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L247S3O0 p w inside
  · subst k
    have same : P258L330S0O0.box = b := Option.some.inj (sourceP258L330S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L330S0O0 p w inside
  · subst k
    have same : P258L330S1O0.box = b := Option.some.inj (sourceP258L330S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L330S1O0 p w inside
  · subst k
    have same : P258L330S2O0.box = b := Option.some.inj (sourceP258L330S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L330S2O0 p w inside
  · subst k
    have same : P258L330S3O0.box = b := Option.some.inj (sourceP258L330S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L330S3O0 p w inside
  · subst k
    have same : P258L330S4O0.box = b := Option.some.inj (sourceP258L330S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L330S4O0 p w inside
  · subst k
    have same : P258L404S0O0.box = b := Option.some.inj (sourceP258L404S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L404S0O0 p w inside
  · subst k
    have same : P258L404S1O0.box = b := Option.some.inj (sourceP258L404S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L404S1O0 p w inside
  · subst k
    have same : P258L404S2O0.box = b := Option.some.inj (sourceP258L404S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L404S2O0 p w inside
  · subst k
    have same : P258L404S4O0.box = b := Option.some.inj (sourceP258L404S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L404S4O0 p w inside
  · subst k
    have same : P258L404S8O0.box = b := Option.some.inj (sourceP258L404S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L404S8O0 p w inside
  · subst k
    have same : P258L404S10O0.box = b := Option.some.inj (sourceP258L404S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L404S10O0 p w inside
  · subst k
    have same : P258L418S0O0.box = b := Option.some.inj (sourceP258L418S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L418S0O0 p w inside
  · subst k
    have same : P258L418S1O0.box = b := Option.some.inj (sourceP258L418S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L418S1O0 p w inside
  · subst k
    have same : P258L418S2O0.box = b := Option.some.inj (sourceP258L418S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L418S2O0 p w inside
  · subst k
    have same : P258L421S0O0.box = b := Option.some.inj (sourceP258L421S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0001.rowP258L421S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0258Block0001
