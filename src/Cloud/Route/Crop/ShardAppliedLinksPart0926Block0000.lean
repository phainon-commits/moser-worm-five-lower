import Cloud.Route.Crop.AppliedLinksPart0926Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0926Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((926,405,1,0),P926L405S1O0.box),((926,405,2,0),P926L405S2O0.box),((926,405,3,0),P926L405S3O0.box),((926,405,4,0),P926L405S4O0.box),((926,405,5,0),P926L405S5O0.box),((926,405,6,0),P926L405S6O0.box),((926,405,7,0),P926L405S7O0.box),((926,405,8,0),P926L405S8O0.box),((926,405,9,0),P926L405S9O0.box),((926,405,10,0),P926L405S10O0.box),((926,405,11,0),P926L405S11O0.box),((926,445,0,0),P926L445S0O0.box),((926,445,1,0),P926L445S1O0.box),((926,445,2,0),P926L445S2O0.box),((926,445,3,0),P926L445S3O0.box),((926,449,0,0),P926L449S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP926L405S1O0 : source (926,405,1,0) = some P926L405S1O0.box := by decide +kernel
theorem sourceP926L405S2O0 : source (926,405,2,0) = some P926L405S2O0.box := by decide +kernel
theorem sourceP926L405S3O0 : source (926,405,3,0) = some P926L405S3O0.box := by decide +kernel
theorem sourceP926L405S4O0 : source (926,405,4,0) = some P926L405S4O0.box := by decide +kernel
theorem sourceP926L405S5O0 : source (926,405,5,0) = some P926L405S5O0.box := by decide +kernel
theorem sourceP926L405S6O0 : source (926,405,6,0) = some P926L405S6O0.box := by decide +kernel
theorem sourceP926L405S7O0 : source (926,405,7,0) = some P926L405S7O0.box := by decide +kernel
theorem sourceP926L405S8O0 : source (926,405,8,0) = some P926L405S8O0.box := by decide +kernel
theorem sourceP926L405S9O0 : source (926,405,9,0) = some P926L405S9O0.box := by decide +kernel
theorem sourceP926L405S10O0 : source (926,405,10,0) = some P926L405S10O0.box := by decide +kernel
theorem sourceP926L405S11O0 : source (926,405,11,0) = some P926L405S11O0.box := by decide +kernel
theorem sourceP926L445S0O0 : source (926,445,0,0) = some P926L445S0O0.box := by decide +kernel
theorem sourceP926L445S1O0 : source (926,445,1,0) = some P926L445S1O0.box := by decide +kernel
theorem sourceP926L445S2O0 : source (926,445,2,0) = some P926L445S2O0.box := by decide +kernel
theorem sourceP926L445S3O0 : source (926,445,3,0) = some P926L445S3O0.box := by decide +kernel
theorem sourceP926L449S0O0 : source (926,449,0,0) = some P926L449S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (926,405,1,0) ∨ k = (926,405,2,0) ∨ k = (926,405,3,0) ∨ k = (926,405,4,0) ∨ k = (926,405,5,0) ∨ k = (926,405,6,0) ∨ k = (926,405,7,0) ∨ k = (926,405,8,0) ∨ k = (926,405,9,0) ∨ k = (926,405,10,0) ∨ k = (926,405,11,0) ∨ k = (926,445,0,0) ∨ k = (926,445,1,0) ∨ k = (926,445,2,0) ∨ k = (926,445,3,0) ∨ k = (926,449,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0926.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P926L405S1O0.box = b := Option.some.inj (sourceP926L405S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S1O0 p w inside
  · subst k
    have same : P926L405S2O0.box = b := Option.some.inj (sourceP926L405S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S2O0 p w inside
  · subst k
    have same : P926L405S3O0.box = b := Option.some.inj (sourceP926L405S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S3O0 p w inside
  · subst k
    have same : P926L405S4O0.box = b := Option.some.inj (sourceP926L405S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S4O0 p w inside
  · subst k
    have same : P926L405S5O0.box = b := Option.some.inj (sourceP926L405S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S5O0 p w inside
  · subst k
    have same : P926L405S6O0.box = b := Option.some.inj (sourceP926L405S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S6O0 p w inside
  · subst k
    have same : P926L405S7O0.box = b := Option.some.inj (sourceP926L405S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S7O0 p w inside
  · subst k
    have same : P926L405S8O0.box = b := Option.some.inj (sourceP926L405S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S8O0 p w inside
  · subst k
    have same : P926L405S9O0.box = b := Option.some.inj (sourceP926L405S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S9O0 p w inside
  · subst k
    have same : P926L405S10O0.box = b := Option.some.inj (sourceP926L405S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S10O0 p w inside
  · subst k
    have same : P926L405S11O0.box = b := Option.some.inj (sourceP926L405S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L405S11O0 p w inside
  · subst k
    have same : P926L445S0O0.box = b := Option.some.inj (sourceP926L445S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L445S0O0 p w inside
  · subst k
    have same : P926L445S1O0.box = b := Option.some.inj (sourceP926L445S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L445S1O0 p w inside
  · subst k
    have same : P926L445S2O0.box = b := Option.some.inj (sourceP926L445S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L445S2O0 p w inside
  · subst k
    have same : P926L445S3O0.box = b := Option.some.inj (sourceP926L445S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L445S3O0 p w inside
  · subst k
    have same : P926L449S0O0.box = b := Option.some.inj (sourceP926L449S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0926Block0000.rowP926L449S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0926Block0000
