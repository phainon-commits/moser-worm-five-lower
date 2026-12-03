import Cloud.Route.Crop.AppliedLinksPart0268Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((268,33,0,0),P268L33S0O0.box),((268,622,0,0),P268L622S0O0.box),((268,915,0,0),P268L915S0O0.box),((268,915,1,0),P268L915S1O0.box),((268,915,2,0),P268L915S2O0.box),((268,929,0,0),P268L929S0O0.box),((268,929,1,0),P268L929S1O0.box),((268,929,2,0),P268L929S2O0.box),((268,929,3,0),P268L929S3O0.box),((268,929,4,0),P268L929S4O0.box),((268,992,0,0),P268L992S0O0.box),((268,992,1,0),P268L992S1O0.box),((268,992,2,0),P268L992S2O0.box),((268,992,3,0),P268L992S3O0.box),((268,992,4,0),P268L992S4O0.box),((268,992,5,0),P268L992S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP268L33S0O0 : source (268,33,0,0) = some P268L33S0O0.box := by decide +kernel
theorem sourceP268L622S0O0 : source (268,622,0,0) = some P268L622S0O0.box := by decide +kernel
theorem sourceP268L915S0O0 : source (268,915,0,0) = some P268L915S0O0.box := by decide +kernel
theorem sourceP268L915S1O0 : source (268,915,1,0) = some P268L915S1O0.box := by decide +kernel
theorem sourceP268L915S2O0 : source (268,915,2,0) = some P268L915S2O0.box := by decide +kernel
theorem sourceP268L929S0O0 : source (268,929,0,0) = some P268L929S0O0.box := by decide +kernel
theorem sourceP268L929S1O0 : source (268,929,1,0) = some P268L929S1O0.box := by decide +kernel
theorem sourceP268L929S2O0 : source (268,929,2,0) = some P268L929S2O0.box := by decide +kernel
theorem sourceP268L929S3O0 : source (268,929,3,0) = some P268L929S3O0.box := by decide +kernel
theorem sourceP268L929S4O0 : source (268,929,4,0) = some P268L929S4O0.box := by decide +kernel
theorem sourceP268L992S0O0 : source (268,992,0,0) = some P268L992S0O0.box := by decide +kernel
theorem sourceP268L992S1O0 : source (268,992,1,0) = some P268L992S1O0.box := by decide +kernel
theorem sourceP268L992S2O0 : source (268,992,2,0) = some P268L992S2O0.box := by decide +kernel
theorem sourceP268L992S3O0 : source (268,992,3,0) = some P268L992S3O0.box := by decide +kernel
theorem sourceP268L992S4O0 : source (268,992,4,0) = some P268L992S4O0.box := by decide +kernel
theorem sourceP268L992S5O0 : source (268,992,5,0) = some P268L992S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (268,33,0,0) ∨ k = (268,622,0,0) ∨ k = (268,915,0,0) ∨ k = (268,915,1,0) ∨ k = (268,915,2,0) ∨ k = (268,929,0,0) ∨ k = (268,929,1,0) ∨ k = (268,929,2,0) ∨ k = (268,929,3,0) ∨ k = (268,929,4,0) ∨ k = (268,992,0,0) ∨ k = (268,992,1,0) ∨ k = (268,992,2,0) ∨ k = (268,992,3,0) ∨ k = (268,992,4,0) ∨ k = (268,992,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0268.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P268L33S0O0.box = b := Option.some.inj (sourceP268L33S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L33S0O0 p w inside
  · subst k
    have same : P268L622S0O0.box = b := Option.some.inj (sourceP268L622S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L622S0O0 p w inside
  · subst k
    have same : P268L915S0O0.box = b := Option.some.inj (sourceP268L915S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L915S0O0 p w inside
  · subst k
    have same : P268L915S1O0.box = b := Option.some.inj (sourceP268L915S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L915S1O0 p w inside
  · subst k
    have same : P268L915S2O0.box = b := Option.some.inj (sourceP268L915S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L915S2O0 p w inside
  · subst k
    have same : P268L929S0O0.box = b := Option.some.inj (sourceP268L929S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L929S0O0 p w inside
  · subst k
    have same : P268L929S1O0.box = b := Option.some.inj (sourceP268L929S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L929S1O0 p w inside
  · subst k
    have same : P268L929S2O0.box = b := Option.some.inj (sourceP268L929S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L929S2O0 p w inside
  · subst k
    have same : P268L929S3O0.box = b := Option.some.inj (sourceP268L929S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L929S3O0 p w inside
  · subst k
    have same : P268L929S4O0.box = b := Option.some.inj (sourceP268L929S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L929S4O0 p w inside
  · subst k
    have same : P268L992S0O0.box = b := Option.some.inj (sourceP268L992S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L992S0O0 p w inside
  · subst k
    have same : P268L992S1O0.box = b := Option.some.inj (sourceP268L992S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L992S1O0 p w inside
  · subst k
    have same : P268L992S2O0.box = b := Option.some.inj (sourceP268L992S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L992S2O0 p w inside
  · subst k
    have same : P268L992S3O0.box = b := Option.some.inj (sourceP268L992S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L992S3O0 p w inside
  · subst k
    have same : P268L992S4O0.box = b := Option.some.inj (sourceP268L992S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L992S4O0 p w inside
  · subst k
    have same : P268L992S5O0.box = b := Option.some.inj (sourceP268L992S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0000.rowP268L992S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0000
