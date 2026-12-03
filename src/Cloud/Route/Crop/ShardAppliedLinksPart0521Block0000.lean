import Cloud.Route.Crop.AppliedLinksPart0521Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0521Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((521,232,0,0),P521L232S0O0.box),((521,232,1,0),P521L232S1O0.box),((521,232,9,0),P521L232S9O0.box),((521,250,1,0),P521L250S1O0.box),((521,258,0,0),P521L258S0O0.box),((521,258,1,0),P521L258S1O0.box),((521,286,0,0),P521L286S0O0.box),((521,295,0,0),P521L295S0O0.box),((521,295,1,0),P521L295S1O0.box),((521,295,2,0),P521L295S2O0.box),((521,295,3,0),P521L295S3O0.box),((521,299,0,0),P521L299S0O0.box),((521,299,1,0),P521L299S1O0.box),((521,299,2,0),P521L299S2O0.box),((521,301,0,0),P521L301S0O0.box),((521,301,1,0),P521L301S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP521L232S0O0 : source (521,232,0,0) = some P521L232S0O0.box := by decide +kernel
theorem sourceP521L232S1O0 : source (521,232,1,0) = some P521L232S1O0.box := by decide +kernel
theorem sourceP521L232S9O0 : source (521,232,9,0) = some P521L232S9O0.box := by decide +kernel
theorem sourceP521L250S1O0 : source (521,250,1,0) = some P521L250S1O0.box := by decide +kernel
theorem sourceP521L258S0O0 : source (521,258,0,0) = some P521L258S0O0.box := by decide +kernel
theorem sourceP521L258S1O0 : source (521,258,1,0) = some P521L258S1O0.box := by decide +kernel
theorem sourceP521L286S0O0 : source (521,286,0,0) = some P521L286S0O0.box := by decide +kernel
theorem sourceP521L295S0O0 : source (521,295,0,0) = some P521L295S0O0.box := by decide +kernel
theorem sourceP521L295S1O0 : source (521,295,1,0) = some P521L295S1O0.box := by decide +kernel
theorem sourceP521L295S2O0 : source (521,295,2,0) = some P521L295S2O0.box := by decide +kernel
theorem sourceP521L295S3O0 : source (521,295,3,0) = some P521L295S3O0.box := by decide +kernel
theorem sourceP521L299S0O0 : source (521,299,0,0) = some P521L299S0O0.box := by decide +kernel
theorem sourceP521L299S1O0 : source (521,299,1,0) = some P521L299S1O0.box := by decide +kernel
theorem sourceP521L299S2O0 : source (521,299,2,0) = some P521L299S2O0.box := by decide +kernel
theorem sourceP521L301S0O0 : source (521,301,0,0) = some P521L301S0O0.box := by decide +kernel
theorem sourceP521L301S1O0 : source (521,301,1,0) = some P521L301S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (521,232,0,0) ∨ k = (521,232,1,0) ∨ k = (521,232,9,0) ∨ k = (521,250,1,0) ∨ k = (521,258,0,0) ∨ k = (521,258,1,0) ∨ k = (521,286,0,0) ∨ k = (521,295,0,0) ∨ k = (521,295,1,0) ∨ k = (521,295,2,0) ∨ k = (521,295,3,0) ∨ k = (521,299,0,0) ∨ k = (521,299,1,0) ∨ k = (521,299,2,0) ∨ k = (521,301,0,0) ∨ k = (521,301,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0521.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P521L232S0O0.box = b := Option.some.inj (sourceP521L232S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L232S0O0 p w inside
  · subst k
    have same : P521L232S1O0.box = b := Option.some.inj (sourceP521L232S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L232S1O0 p w inside
  · subst k
    have same : P521L232S9O0.box = b := Option.some.inj (sourceP521L232S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L232S9O0 p w inside
  · subst k
    have same : P521L250S1O0.box = b := Option.some.inj (sourceP521L250S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L250S1O0 p w inside
  · subst k
    have same : P521L258S0O0.box = b := Option.some.inj (sourceP521L258S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L258S0O0 p w inside
  · subst k
    have same : P521L258S1O0.box = b := Option.some.inj (sourceP521L258S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L258S1O0 p w inside
  · subst k
    have same : P521L286S0O0.box = b := Option.some.inj (sourceP521L286S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L286S0O0 p w inside
  · subst k
    have same : P521L295S0O0.box = b := Option.some.inj (sourceP521L295S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L295S0O0 p w inside
  · subst k
    have same : P521L295S1O0.box = b := Option.some.inj (sourceP521L295S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L295S1O0 p w inside
  · subst k
    have same : P521L295S2O0.box = b := Option.some.inj (sourceP521L295S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L295S2O0 p w inside
  · subst k
    have same : P521L295S3O0.box = b := Option.some.inj (sourceP521L295S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L295S3O0 p w inside
  · subst k
    have same : P521L299S0O0.box = b := Option.some.inj (sourceP521L299S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L299S0O0 p w inside
  · subst k
    have same : P521L299S1O0.box = b := Option.some.inj (sourceP521L299S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L299S1O0 p w inside
  · subst k
    have same : P521L299S2O0.box = b := Option.some.inj (sourceP521L299S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L299S2O0 p w inside
  · subst k
    have same : P521L301S0O0.box = b := Option.some.inj (sourceP521L301S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L301S0O0 p w inside
  · subst k
    have same : P521L301S1O0.box = b := Option.some.inj (sourceP521L301S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0521Block0000.rowP521L301S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0521Block0000
