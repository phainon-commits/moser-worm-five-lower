import Cloud.Route.Crop.AppliedLinksPart0002Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((2,971,1,0),P2L971S1O0.box),((2,971,2,0),P2L971S2O0.box),((2,971,3,0),P2L971S3O0.box),((2,979,0,0),P2L979S0O0.box),((2,979,1,0),P2L979S1O0.box),((2,979,2,0),P2L979S2O0.box),((2,979,3,0),P2L979S3O0.box),((2,979,4,0),P2L979S4O0.box),((2,979,5,0),P2L979S5O0.box),((2,979,6,0),P2L979S6O0.box),((2,998,0,0),P2L998S0O0.box),((2,998,1,0),P2L998S1O0.box),((2,998,2,0),P2L998S2O0.box),((2,998,3,0),P2L998S3O0.box),((2,998,4,0),P2L998S4O0.box),((2,1007,0,0),P2L1007S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP2L971S1O0 : source (2,971,1,0) = some P2L971S1O0.box := by decide +kernel
theorem sourceP2L971S2O0 : source (2,971,2,0) = some P2L971S2O0.box := by decide +kernel
theorem sourceP2L971S3O0 : source (2,971,3,0) = some P2L971S3O0.box := by decide +kernel
theorem sourceP2L979S0O0 : source (2,979,0,0) = some P2L979S0O0.box := by decide +kernel
theorem sourceP2L979S1O0 : source (2,979,1,0) = some P2L979S1O0.box := by decide +kernel
theorem sourceP2L979S2O0 : source (2,979,2,0) = some P2L979S2O0.box := by decide +kernel
theorem sourceP2L979S3O0 : source (2,979,3,0) = some P2L979S3O0.box := by decide +kernel
theorem sourceP2L979S4O0 : source (2,979,4,0) = some P2L979S4O0.box := by decide +kernel
theorem sourceP2L979S5O0 : source (2,979,5,0) = some P2L979S5O0.box := by decide +kernel
theorem sourceP2L979S6O0 : source (2,979,6,0) = some P2L979S6O0.box := by decide +kernel
theorem sourceP2L998S0O0 : source (2,998,0,0) = some P2L998S0O0.box := by decide +kernel
theorem sourceP2L998S1O0 : source (2,998,1,0) = some P2L998S1O0.box := by decide +kernel
theorem sourceP2L998S2O0 : source (2,998,2,0) = some P2L998S2O0.box := by decide +kernel
theorem sourceP2L998S3O0 : source (2,998,3,0) = some P2L998S3O0.box := by decide +kernel
theorem sourceP2L998S4O0 : source (2,998,4,0) = some P2L998S4O0.box := by decide +kernel
theorem sourceP2L1007S0O0 : source (2,1007,0,0) = some P2L1007S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (2,971,1,0) ∨ k = (2,971,2,0) ∨ k = (2,971,3,0) ∨ k = (2,979,0,0) ∨ k = (2,979,1,0) ∨ k = (2,979,2,0) ∨ k = (2,979,3,0) ∨ k = (2,979,4,0) ∨ k = (2,979,5,0) ∨ k = (2,979,6,0) ∨ k = (2,998,0,0) ∨ k = (2,998,1,0) ∨ k = (2,998,2,0) ∨ k = (2,998,3,0) ∨ k = (2,998,4,0) ∨ k = (2,1007,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0002.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P2L971S1O0.box = b := Option.some.inj (sourceP2L971S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L971S1O0 p w inside
  · subst k
    have same : P2L971S2O0.box = b := Option.some.inj (sourceP2L971S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L971S2O0 p w inside
  · subst k
    have same : P2L971S3O0.box = b := Option.some.inj (sourceP2L971S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L971S3O0 p w inside
  · subst k
    have same : P2L979S0O0.box = b := Option.some.inj (sourceP2L979S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L979S0O0 p w inside
  · subst k
    have same : P2L979S1O0.box = b := Option.some.inj (sourceP2L979S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L979S1O0 p w inside
  · subst k
    have same : P2L979S2O0.box = b := Option.some.inj (sourceP2L979S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L979S2O0 p w inside
  · subst k
    have same : P2L979S3O0.box = b := Option.some.inj (sourceP2L979S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L979S3O0 p w inside
  · subst k
    have same : P2L979S4O0.box = b := Option.some.inj (sourceP2L979S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L979S4O0 p w inside
  · subst k
    have same : P2L979S5O0.box = b := Option.some.inj (sourceP2L979S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L979S5O0 p w inside
  · subst k
    have same : P2L979S6O0.box = b := Option.some.inj (sourceP2L979S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L979S6O0 p w inside
  · subst k
    have same : P2L998S0O0.box = b := Option.some.inj (sourceP2L998S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L998S0O0 p w inside
  · subst k
    have same : P2L998S1O0.box = b := Option.some.inj (sourceP2L998S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L998S1O0 p w inside
  · subst k
    have same : P2L998S2O0.box = b := Option.some.inj (sourceP2L998S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L998S2O0 p w inside
  · subst k
    have same : P2L998S3O0.box = b := Option.some.inj (sourceP2L998S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L998S3O0 p w inside
  · subst k
    have same : P2L998S4O0.box = b := Option.some.inj (sourceP2L998S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L998S4O0 p w inside
  · subst k
    have same : P2L1007S0O0.box = b := Option.some.inj (sourceP2L1007S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0006.rowP2L1007S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0006
