import Cloud.Route.Crop.AppliedLinksPart0523Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0523Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((523,329,0,0),P523L329S0O0.box),((523,329,1,0),P523L329S1O0.box),((523,329,2,0),P523L329S2O0.box),((523,329,3,0),P523L329S3O0.box),((523,329,4,0),P523L329S4O0.box),((523,329,5,0),P523L329S5O0.box),((523,329,6,0),P523L329S6O0.box),((523,329,10,0),P523L329S10O0.box),((523,333,3,0),P523L333S3O0.box),((523,345,0,0),P523L345S0O0.box),((523,345,1,0),P523L345S1O0.box),((523,345,2,0),P523L345S2O0.box),((523,345,3,0),P523L345S3O0.box),((523,345,4,0),P523L345S4O0.box),((523,354,7,0),P523L354S7O0.box),((523,365,0,0),P523L365S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP523L329S0O0 : source (523,329,0,0) = some P523L329S0O0.box := by decide +kernel
theorem sourceP523L329S1O0 : source (523,329,1,0) = some P523L329S1O0.box := by decide +kernel
theorem sourceP523L329S2O0 : source (523,329,2,0) = some P523L329S2O0.box := by decide +kernel
theorem sourceP523L329S3O0 : source (523,329,3,0) = some P523L329S3O0.box := by decide +kernel
theorem sourceP523L329S4O0 : source (523,329,4,0) = some P523L329S4O0.box := by decide +kernel
theorem sourceP523L329S5O0 : source (523,329,5,0) = some P523L329S5O0.box := by decide +kernel
theorem sourceP523L329S6O0 : source (523,329,6,0) = some P523L329S6O0.box := by decide +kernel
theorem sourceP523L329S10O0 : source (523,329,10,0) = some P523L329S10O0.box := by decide +kernel
theorem sourceP523L333S3O0 : source (523,333,3,0) = some P523L333S3O0.box := by decide +kernel
theorem sourceP523L345S0O0 : source (523,345,0,0) = some P523L345S0O0.box := by decide +kernel
theorem sourceP523L345S1O0 : source (523,345,1,0) = some P523L345S1O0.box := by decide +kernel
theorem sourceP523L345S2O0 : source (523,345,2,0) = some P523L345S2O0.box := by decide +kernel
theorem sourceP523L345S3O0 : source (523,345,3,0) = some P523L345S3O0.box := by decide +kernel
theorem sourceP523L345S4O0 : source (523,345,4,0) = some P523L345S4O0.box := by decide +kernel
theorem sourceP523L354S7O0 : source (523,354,7,0) = some P523L354S7O0.box := by decide +kernel
theorem sourceP523L365S0O0 : source (523,365,0,0) = some P523L365S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (523,329,0,0) ∨ k = (523,329,1,0) ∨ k = (523,329,2,0) ∨ k = (523,329,3,0) ∨ k = (523,329,4,0) ∨ k = (523,329,5,0) ∨ k = (523,329,6,0) ∨ k = (523,329,10,0) ∨ k = (523,333,3,0) ∨ k = (523,345,0,0) ∨ k = (523,345,1,0) ∨ k = (523,345,2,0) ∨ k = (523,345,3,0) ∨ k = (523,345,4,0) ∨ k = (523,354,7,0) ∨ k = (523,365,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0523.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P523L329S0O0.box = b := Option.some.inj (sourceP523L329S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L329S0O0 p w inside
  · subst k
    have same : P523L329S1O0.box = b := Option.some.inj (sourceP523L329S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L329S1O0 p w inside
  · subst k
    have same : P523L329S2O0.box = b := Option.some.inj (sourceP523L329S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L329S2O0 p w inside
  · subst k
    have same : P523L329S3O0.box = b := Option.some.inj (sourceP523L329S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L329S3O0 p w inside
  · subst k
    have same : P523L329S4O0.box = b := Option.some.inj (sourceP523L329S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L329S4O0 p w inside
  · subst k
    have same : P523L329S5O0.box = b := Option.some.inj (sourceP523L329S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L329S5O0 p w inside
  · subst k
    have same : P523L329S6O0.box = b := Option.some.inj (sourceP523L329S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L329S6O0 p w inside
  · subst k
    have same : P523L329S10O0.box = b := Option.some.inj (sourceP523L329S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L329S10O0 p w inside
  · subst k
    have same : P523L333S3O0.box = b := Option.some.inj (sourceP523L333S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L333S3O0 p w inside
  · subst k
    have same : P523L345S0O0.box = b := Option.some.inj (sourceP523L345S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L345S0O0 p w inside
  · subst k
    have same : P523L345S1O0.box = b := Option.some.inj (sourceP523L345S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L345S1O0 p w inside
  · subst k
    have same : P523L345S2O0.box = b := Option.some.inj (sourceP523L345S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L345S2O0 p w inside
  · subst k
    have same : P523L345S3O0.box = b := Option.some.inj (sourceP523L345S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L345S3O0 p w inside
  · subst k
    have same : P523L345S4O0.box = b := Option.some.inj (sourceP523L345S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L345S4O0 p w inside
  · subst k
    have same : P523L354S7O0.box = b := Option.some.inj (sourceP523L354S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L354S7O0 p w inside
  · subst k
    have same : P523L365S0O0.box = b := Option.some.inj (sourceP523L365S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0001.rowP523L365S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0523Block0001
