import Cloud.Route.Crop.AppliedLinksPart0255Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0255Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((255,735,0,0),P255L735S0O0.box),((255,735,1,0),P255L735S1O0.box),((255,735,2,0),P255L735S2O0.box),((255,735,3,0),P255L735S3O0.box),((255,735,4,0),P255L735S4O0.box),((255,735,5,0),P255L735S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP255L735S0O0 : source (255,735,0,0) = some P255L735S0O0.box := by decide +kernel
theorem sourceP255L735S1O0 : source (255,735,1,0) = some P255L735S1O0.box := by decide +kernel
theorem sourceP255L735S2O0 : source (255,735,2,0) = some P255L735S2O0.box := by decide +kernel
theorem sourceP255L735S3O0 : source (255,735,3,0) = some P255L735S3O0.box := by decide +kernel
theorem sourceP255L735S4O0 : source (255,735,4,0) = some P255L735S4O0.box := by decide +kernel
theorem sourceP255L735S5O0 : source (255,735,5,0) = some P255L735S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (255,735,0,0) ∨ k = (255,735,1,0) ∨ k = (255,735,2,0) ∨ k = (255,735,3,0) ∨ k = (255,735,4,0) ∨ k = (255,735,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0255.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5
  · subst k
    have same : P255L735S0O0.box = b := Option.some.inj (sourceP255L735S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0001.rowP255L735S0O0 p w inside
  · subst k
    have same : P255L735S1O0.box = b := Option.some.inj (sourceP255L735S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0001.rowP255L735S1O0 p w inside
  · subst k
    have same : P255L735S2O0.box = b := Option.some.inj (sourceP255L735S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0001.rowP255L735S2O0 p w inside
  · subst k
    have same : P255L735S3O0.box = b := Option.some.inj (sourceP255L735S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0001.rowP255L735S3O0 p w inside
  · subst k
    have same : P255L735S4O0.box = b := Option.some.inj (sourceP255L735S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0001.rowP255L735S4O0 p w inside
  · subst k
    have same : P255L735S5O0.box = b := Option.some.inj (sourceP255L735S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0001.rowP255L735S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0255Block0001
