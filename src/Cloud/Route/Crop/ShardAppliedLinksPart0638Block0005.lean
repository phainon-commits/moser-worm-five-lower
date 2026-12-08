import Cloud.Route.Crop.AppliedLinksPart0638Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((638,3492,0,0),P638L3492S0O0.box),((638,3492,1,0),P638L3492S1O0.box),((638,3492,2,0),P638L3492S2O0.box),((638,3492,3,0),P638L3492S3O0.box),((638,3512,0,0),P638L3512S0O0.box),((638,3535,0,0),P638L3535S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP638L3492S0O0 : source (638,3492,0,0) = some P638L3492S0O0.box := by decide +kernel
theorem sourceP638L3492S1O0 : source (638,3492,1,0) = some P638L3492S1O0.box := by decide +kernel
theorem sourceP638L3492S2O0 : source (638,3492,2,0) = some P638L3492S2O0.box := by decide +kernel
theorem sourceP638L3492S3O0 : source (638,3492,3,0) = some P638L3492S3O0.box := by decide +kernel
theorem sourceP638L3512S0O0 : source (638,3512,0,0) = some P638L3512S0O0.box := by decide +kernel
theorem sourceP638L3535S0O0 : source (638,3535,0,0) = some P638L3535S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (638,3492,0,0) ∨ k = (638,3492,1,0) ∨ k = (638,3492,2,0) ∨ k = (638,3492,3,0) ∨ k = (638,3512,0,0) ∨ k = (638,3535,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0638.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5
  · subst k
    have same : P638L3492S0O0.box = b := Option.some.inj (sourceP638L3492S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0005.rowP638L3492S0O0 p w inside
  · subst k
    have same : P638L3492S1O0.box = b := Option.some.inj (sourceP638L3492S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0005.rowP638L3492S1O0 p w inside
  · subst k
    have same : P638L3492S2O0.box = b := Option.some.inj (sourceP638L3492S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0005.rowP638L3492S2O0 p w inside
  · subst k
    have same : P638L3492S3O0.box = b := Option.some.inj (sourceP638L3492S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0005.rowP638L3492S3O0 p w inside
  · subst k
    have same : P638L3512S0O0.box = b := Option.some.inj (sourceP638L3512S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0005.rowP638L3512S0O0 p w inside
  · subst k
    have same : P638L3535S0O0.box = b := Option.some.inj (sourceP638L3535S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0005.rowP638L3535S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0005
