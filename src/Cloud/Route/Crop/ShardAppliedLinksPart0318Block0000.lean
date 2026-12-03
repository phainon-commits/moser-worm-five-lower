import Cloud.Route.Crop.AppliedLinksPart0318Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0318Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((318,67,2,0),P318L67S2O0.box),((318,67,3,0),P318L67S3O0.box),((318,67,4,0),P318L67S4O0.box),((318,210,0,0),P318L210S0O0.box),((318,380,3,0),P318L380S3O0.box),((318,404,5,0),P318L404S5O0.box),((318,718,2,0),P318L718S2O0.box),((318,726,3,0),P318L726S3O0.box),((318,732,0,0),P318L732S0O0.box),((318,732,1,0),P318L732S1O0.box),((318,834,0,0),P318L834S0O0.box),((318,834,5,0),P318L834S5O0.box),((318,834,6,0),P318L834S6O0.box),((318,839,0,0),P318L839S0O0.box),((318,839,1,0),P318L839S1O0.box),((318,839,3,0),P318L839S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP318L67S2O0 : source (318,67,2,0) = some P318L67S2O0.box := by decide +kernel
theorem sourceP318L67S3O0 : source (318,67,3,0) = some P318L67S3O0.box := by decide +kernel
theorem sourceP318L67S4O0 : source (318,67,4,0) = some P318L67S4O0.box := by decide +kernel
theorem sourceP318L210S0O0 : source (318,210,0,0) = some P318L210S0O0.box := by decide +kernel
theorem sourceP318L380S3O0 : source (318,380,3,0) = some P318L380S3O0.box := by decide +kernel
theorem sourceP318L404S5O0 : source (318,404,5,0) = some P318L404S5O0.box := by decide +kernel
theorem sourceP318L718S2O0 : source (318,718,2,0) = some P318L718S2O0.box := by decide +kernel
theorem sourceP318L726S3O0 : source (318,726,3,0) = some P318L726S3O0.box := by decide +kernel
theorem sourceP318L732S0O0 : source (318,732,0,0) = some P318L732S0O0.box := by decide +kernel
theorem sourceP318L732S1O0 : source (318,732,1,0) = some P318L732S1O0.box := by decide +kernel
theorem sourceP318L834S0O0 : source (318,834,0,0) = some P318L834S0O0.box := by decide +kernel
theorem sourceP318L834S5O0 : source (318,834,5,0) = some P318L834S5O0.box := by decide +kernel
theorem sourceP318L834S6O0 : source (318,834,6,0) = some P318L834S6O0.box := by decide +kernel
theorem sourceP318L839S0O0 : source (318,839,0,0) = some P318L839S0O0.box := by decide +kernel
theorem sourceP318L839S1O0 : source (318,839,1,0) = some P318L839S1O0.box := by decide +kernel
theorem sourceP318L839S3O0 : source (318,839,3,0) = some P318L839S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (318,67,2,0) ∨ k = (318,67,3,0) ∨ k = (318,67,4,0) ∨ k = (318,210,0,0) ∨ k = (318,380,3,0) ∨ k = (318,404,5,0) ∨ k = (318,718,2,0) ∨ k = (318,726,3,0) ∨ k = (318,732,0,0) ∨ k = (318,732,1,0) ∨ k = (318,834,0,0) ∨ k = (318,834,5,0) ∨ k = (318,834,6,0) ∨ k = (318,839,0,0) ∨ k = (318,839,1,0) ∨ k = (318,839,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0318.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P318L67S2O0.box = b := Option.some.inj (sourceP318L67S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L67S2O0 p w inside
  · subst k
    have same : P318L67S3O0.box = b := Option.some.inj (sourceP318L67S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L67S3O0 p w inside
  · subst k
    have same : P318L67S4O0.box = b := Option.some.inj (sourceP318L67S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L67S4O0 p w inside
  · subst k
    have same : P318L210S0O0.box = b := Option.some.inj (sourceP318L210S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L210S0O0 p w inside
  · subst k
    have same : P318L380S3O0.box = b := Option.some.inj (sourceP318L380S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L380S3O0 p w inside
  · subst k
    have same : P318L404S5O0.box = b := Option.some.inj (sourceP318L404S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L404S5O0 p w inside
  · subst k
    have same : P318L718S2O0.box = b := Option.some.inj (sourceP318L718S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L718S2O0 p w inside
  · subst k
    have same : P318L726S3O0.box = b := Option.some.inj (sourceP318L726S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L726S3O0 p w inside
  · subst k
    have same : P318L732S0O0.box = b := Option.some.inj (sourceP318L732S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L732S0O0 p w inside
  · subst k
    have same : P318L732S1O0.box = b := Option.some.inj (sourceP318L732S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L732S1O0 p w inside
  · subst k
    have same : P318L834S0O0.box = b := Option.some.inj (sourceP318L834S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L834S0O0 p w inside
  · subst k
    have same : P318L834S5O0.box = b := Option.some.inj (sourceP318L834S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L834S5O0 p w inside
  · subst k
    have same : P318L834S6O0.box = b := Option.some.inj (sourceP318L834S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L834S6O0 p w inside
  · subst k
    have same : P318L839S0O0.box = b := Option.some.inj (sourceP318L839S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L839S0O0 p w inside
  · subst k
    have same : P318L839S1O0.box = b := Option.some.inj (sourceP318L839S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L839S1O0 p w inside
  · subst k
    have same : P318L839S3O0.box = b := Option.some.inj (sourceP318L839S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0318Block0000.rowP318L839S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0318Block0000
