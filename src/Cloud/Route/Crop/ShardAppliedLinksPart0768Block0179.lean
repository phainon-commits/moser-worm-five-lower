import Cloud.Route.Crop.AppliedLinksPart0768Block0179
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0179
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28826,11,0),P768L28826S11O0.box),((768,28826,12,0),P768L28826S12O0.box),((768,28831,1,0),P768L28831S1O0.box),((768,28831,2,0),P768L28831S2O0.box),((768,28831,3,0),P768L28831S3O0.box),((768,28831,9,0),P768L28831S9O0.box),((768,28831,10,0),P768L28831S10O0.box),((768,28831,11,0),P768L28831S11O0.box),((768,28836,0,0),P768L28836S0O0.box),((768,28836,1,0),P768L28836S1O0.box),((768,28836,3,0),P768L28836S3O0.box),((768,28836,4,0),P768L28836S4O0.box),((768,28836,5,0),P768L28836S5O0.box),((768,28841,3,0),P768L28841S3O0.box),((768,28841,4,0),P768L28841S4O0.box),((768,28846,0,0),P768L28846S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28826S11O0 : source (768,28826,11,0) = some P768L28826S11O0.box := by decide +kernel
theorem sourceP768L28826S12O0 : source (768,28826,12,0) = some P768L28826S12O0.box := by decide +kernel
theorem sourceP768L28831S1O0 : source (768,28831,1,0) = some P768L28831S1O0.box := by decide +kernel
theorem sourceP768L28831S2O0 : source (768,28831,2,0) = some P768L28831S2O0.box := by decide +kernel
theorem sourceP768L28831S3O0 : source (768,28831,3,0) = some P768L28831S3O0.box := by decide +kernel
theorem sourceP768L28831S9O0 : source (768,28831,9,0) = some P768L28831S9O0.box := by decide +kernel
theorem sourceP768L28831S10O0 : source (768,28831,10,0) = some P768L28831S10O0.box := by decide +kernel
theorem sourceP768L28831S11O0 : source (768,28831,11,0) = some P768L28831S11O0.box := by decide +kernel
theorem sourceP768L28836S0O0 : source (768,28836,0,0) = some P768L28836S0O0.box := by decide +kernel
theorem sourceP768L28836S1O0 : source (768,28836,1,0) = some P768L28836S1O0.box := by decide +kernel
theorem sourceP768L28836S3O0 : source (768,28836,3,0) = some P768L28836S3O0.box := by decide +kernel
theorem sourceP768L28836S4O0 : source (768,28836,4,0) = some P768L28836S4O0.box := by decide +kernel
theorem sourceP768L28836S5O0 : source (768,28836,5,0) = some P768L28836S5O0.box := by decide +kernel
theorem sourceP768L28841S3O0 : source (768,28841,3,0) = some P768L28841S3O0.box := by decide +kernel
theorem sourceP768L28841S4O0 : source (768,28841,4,0) = some P768L28841S4O0.box := by decide +kernel
theorem sourceP768L28846S0O0 : source (768,28846,0,0) = some P768L28846S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28826,11,0) ∨ k = (768,28826,12,0) ∨ k = (768,28831,1,0) ∨ k = (768,28831,2,0) ∨ k = (768,28831,3,0) ∨ k = (768,28831,9,0) ∨ k = (768,28831,10,0) ∨ k = (768,28831,11,0) ∨ k = (768,28836,0,0) ∨ k = (768,28836,1,0) ∨ k = (768,28836,3,0) ∨ k = (768,28836,4,0) ∨ k = (768,28836,5,0) ∨ k = (768,28841,3,0) ∨ k = (768,28841,4,0) ∨ k = (768,28846,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28826S11O0.box = b := Option.some.inj (sourceP768L28826S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28826S11O0 p w inside
  · subst k
    have same : P768L28826S12O0.box = b := Option.some.inj (sourceP768L28826S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28826S12O0 p w inside
  · subst k
    have same : P768L28831S1O0.box = b := Option.some.inj (sourceP768L28831S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28831S1O0 p w inside
  · subst k
    have same : P768L28831S2O0.box = b := Option.some.inj (sourceP768L28831S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28831S2O0 p w inside
  · subst k
    have same : P768L28831S3O0.box = b := Option.some.inj (sourceP768L28831S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28831S3O0 p w inside
  · subst k
    have same : P768L28831S9O0.box = b := Option.some.inj (sourceP768L28831S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28831S9O0 p w inside
  · subst k
    have same : P768L28831S10O0.box = b := Option.some.inj (sourceP768L28831S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28831S10O0 p w inside
  · subst k
    have same : P768L28831S11O0.box = b := Option.some.inj (sourceP768L28831S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28831S11O0 p w inside
  · subst k
    have same : P768L28836S0O0.box = b := Option.some.inj (sourceP768L28836S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28836S0O0 p w inside
  · subst k
    have same : P768L28836S1O0.box = b := Option.some.inj (sourceP768L28836S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28836S1O0 p w inside
  · subst k
    have same : P768L28836S3O0.box = b := Option.some.inj (sourceP768L28836S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28836S3O0 p w inside
  · subst k
    have same : P768L28836S4O0.box = b := Option.some.inj (sourceP768L28836S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28836S4O0 p w inside
  · subst k
    have same : P768L28836S5O0.box = b := Option.some.inj (sourceP768L28836S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28836S5O0 p w inside
  · subst k
    have same : P768L28841S3O0.box = b := Option.some.inj (sourceP768L28841S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28841S3O0 p w inside
  · subst k
    have same : P768L28841S4O0.box = b := Option.some.inj (sourceP768L28841S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28841S4O0 p w inside
  · subst k
    have same : P768L28846S0O0.box = b := Option.some.inj (sourceP768L28846S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0179.rowP768L28846S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0179
