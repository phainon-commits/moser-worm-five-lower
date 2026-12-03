import Cloud.Route.Crop.AppliedLinksPart0783Block0036
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,4007,1,0),P783L4007S1O0.box),((783,4227,0,0),P783L4227S0O0.box),((783,4386,0,0),P783L4386S0O0.box),((783,4386,1,0),P783L4386S1O0.box),((783,4523,0,0),P783L4523S0O0.box),((783,4643,0,0),P783L4643S0O0.box),((783,4770,0,0),P783L4770S0O0.box),((783,4770,1,0),P783L4770S1O0.box),((783,4770,2,0),P783L4770S2O0.box),((783,4770,3,0),P783L4770S3O0.box),((783,4770,4,0),P783L4770S4O0.box),((783,4781,0,0),P783L4781S0O0.box),((783,4781,1,0),P783L4781S1O0.box),((783,4787,0,0),P783L4787S0O0.box),((783,4796,0,0),P783L4796S0O0.box),((783,4796,1,0),P783L4796S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L4007S1O0 : source (783,4007,1,0) = some P783L4007S1O0.box := by decide +kernel
theorem sourceP783L4227S0O0 : source (783,4227,0,0) = some P783L4227S0O0.box := by decide +kernel
theorem sourceP783L4386S0O0 : source (783,4386,0,0) = some P783L4386S0O0.box := by decide +kernel
theorem sourceP783L4386S1O0 : source (783,4386,1,0) = some P783L4386S1O0.box := by decide +kernel
theorem sourceP783L4523S0O0 : source (783,4523,0,0) = some P783L4523S0O0.box := by decide +kernel
theorem sourceP783L4643S0O0 : source (783,4643,0,0) = some P783L4643S0O0.box := by decide +kernel
theorem sourceP783L4770S0O0 : source (783,4770,0,0) = some P783L4770S0O0.box := by decide +kernel
theorem sourceP783L4770S1O0 : source (783,4770,1,0) = some P783L4770S1O0.box := by decide +kernel
theorem sourceP783L4770S2O0 : source (783,4770,2,0) = some P783L4770S2O0.box := by decide +kernel
theorem sourceP783L4770S3O0 : source (783,4770,3,0) = some P783L4770S3O0.box := by decide +kernel
theorem sourceP783L4770S4O0 : source (783,4770,4,0) = some P783L4770S4O0.box := by decide +kernel
theorem sourceP783L4781S0O0 : source (783,4781,0,0) = some P783L4781S0O0.box := by decide +kernel
theorem sourceP783L4781S1O0 : source (783,4781,1,0) = some P783L4781S1O0.box := by decide +kernel
theorem sourceP783L4787S0O0 : source (783,4787,0,0) = some P783L4787S0O0.box := by decide +kernel
theorem sourceP783L4796S0O0 : source (783,4796,0,0) = some P783L4796S0O0.box := by decide +kernel
theorem sourceP783L4796S1O0 : source (783,4796,1,0) = some P783L4796S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,4007,1,0) ∨ k = (783,4227,0,0) ∨ k = (783,4386,0,0) ∨ k = (783,4386,1,0) ∨ k = (783,4523,0,0) ∨ k = (783,4643,0,0) ∨ k = (783,4770,0,0) ∨ k = (783,4770,1,0) ∨ k = (783,4770,2,0) ∨ k = (783,4770,3,0) ∨ k = (783,4770,4,0) ∨ k = (783,4781,0,0) ∨ k = (783,4781,1,0) ∨ k = (783,4787,0,0) ∨ k = (783,4796,0,0) ∨ k = (783,4796,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L4007S1O0.box = b := Option.some.inj (sourceP783L4007S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4007S1O0 p w inside
  · subst k
    have same : P783L4227S0O0.box = b := Option.some.inj (sourceP783L4227S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4227S0O0 p w inside
  · subst k
    have same : P783L4386S0O0.box = b := Option.some.inj (sourceP783L4386S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4386S0O0 p w inside
  · subst k
    have same : P783L4386S1O0.box = b := Option.some.inj (sourceP783L4386S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4386S1O0 p w inside
  · subst k
    have same : P783L4523S0O0.box = b := Option.some.inj (sourceP783L4523S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4523S0O0 p w inside
  · subst k
    have same : P783L4643S0O0.box = b := Option.some.inj (sourceP783L4643S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4643S0O0 p w inside
  · subst k
    have same : P783L4770S0O0.box = b := Option.some.inj (sourceP783L4770S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4770S0O0 p w inside
  · subst k
    have same : P783L4770S1O0.box = b := Option.some.inj (sourceP783L4770S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4770S1O0 p w inside
  · subst k
    have same : P783L4770S2O0.box = b := Option.some.inj (sourceP783L4770S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4770S2O0 p w inside
  · subst k
    have same : P783L4770S3O0.box = b := Option.some.inj (sourceP783L4770S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4770S3O0 p w inside
  · subst k
    have same : P783L4770S4O0.box = b := Option.some.inj (sourceP783L4770S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4770S4O0 p w inside
  · subst k
    have same : P783L4781S0O0.box = b := Option.some.inj (sourceP783L4781S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4781S0O0 p w inside
  · subst k
    have same : P783L4781S1O0.box = b := Option.some.inj (sourceP783L4781S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4781S1O0 p w inside
  · subst k
    have same : P783L4787S0O0.box = b := Option.some.inj (sourceP783L4787S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4787S0O0 p w inside
  · subst k
    have same : P783L4796S0O0.box = b := Option.some.inj (sourceP783L4796S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4796S0O0 p w inside
  · subst k
    have same : P783L4796S1O0.box = b := Option.some.inj (sourceP783L4796S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0036.rowP783L4796S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0036
