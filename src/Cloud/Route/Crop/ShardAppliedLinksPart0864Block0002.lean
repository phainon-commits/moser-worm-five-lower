import Cloud.Route.Crop.AppliedLinksPart0864Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0864Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((864,3092,1,0),P864L3092S1O0.box),((864,3151,0,0),P864L3151S0O0.box),((864,3151,1,0),P864L3151S1O0.box),((864,3194,2,0),P864L3194S2O0.box),((864,3194,3,0),P864L3194S3O0.box),((864,3194,4,0),P864L3194S4O0.box),((864,3194,5,0),P864L3194S5O0.box),((864,3194,6,0),P864L3194S6O0.box),((864,3220,0,0),P864L3220S0O0.box),((864,3220,1,0),P864L3220S1O0.box),((864,3239,0,0),P864L3239S0O0.box),((864,3239,1,0),P864L3239S1O0.box),((864,3239,2,0),P864L3239S2O0.box),((864,3755,1,0),P864L3755S1O0.box),((864,3755,2,0),P864L3755S2O0.box),((864,3755,3,0),P864L3755S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP864L3092S1O0 : source (864,3092,1,0) = some P864L3092S1O0.box := by decide +kernel
theorem sourceP864L3151S0O0 : source (864,3151,0,0) = some P864L3151S0O0.box := by decide +kernel
theorem sourceP864L3151S1O0 : source (864,3151,1,0) = some P864L3151S1O0.box := by decide +kernel
theorem sourceP864L3194S2O0 : source (864,3194,2,0) = some P864L3194S2O0.box := by decide +kernel
theorem sourceP864L3194S3O0 : source (864,3194,3,0) = some P864L3194S3O0.box := by decide +kernel
theorem sourceP864L3194S4O0 : source (864,3194,4,0) = some P864L3194S4O0.box := by decide +kernel
theorem sourceP864L3194S5O0 : source (864,3194,5,0) = some P864L3194S5O0.box := by decide +kernel
theorem sourceP864L3194S6O0 : source (864,3194,6,0) = some P864L3194S6O0.box := by decide +kernel
theorem sourceP864L3220S0O0 : source (864,3220,0,0) = some P864L3220S0O0.box := by decide +kernel
theorem sourceP864L3220S1O0 : source (864,3220,1,0) = some P864L3220S1O0.box := by decide +kernel
theorem sourceP864L3239S0O0 : source (864,3239,0,0) = some P864L3239S0O0.box := by decide +kernel
theorem sourceP864L3239S1O0 : source (864,3239,1,0) = some P864L3239S1O0.box := by decide +kernel
theorem sourceP864L3239S2O0 : source (864,3239,2,0) = some P864L3239S2O0.box := by decide +kernel
theorem sourceP864L3755S1O0 : source (864,3755,1,0) = some P864L3755S1O0.box := by decide +kernel
theorem sourceP864L3755S2O0 : source (864,3755,2,0) = some P864L3755S2O0.box := by decide +kernel
theorem sourceP864L3755S3O0 : source (864,3755,3,0) = some P864L3755S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (864,3092,1,0) ∨ k = (864,3151,0,0) ∨ k = (864,3151,1,0) ∨ k = (864,3194,2,0) ∨ k = (864,3194,3,0) ∨ k = (864,3194,4,0) ∨ k = (864,3194,5,0) ∨ k = (864,3194,6,0) ∨ k = (864,3220,0,0) ∨ k = (864,3220,1,0) ∨ k = (864,3239,0,0) ∨ k = (864,3239,1,0) ∨ k = (864,3239,2,0) ∨ k = (864,3755,1,0) ∨ k = (864,3755,2,0) ∨ k = (864,3755,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0864.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P864L3092S1O0.box = b := Option.some.inj (sourceP864L3092S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3092S1O0 p w inside
  · subst k
    have same : P864L3151S0O0.box = b := Option.some.inj (sourceP864L3151S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3151S0O0 p w inside
  · subst k
    have same : P864L3151S1O0.box = b := Option.some.inj (sourceP864L3151S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3151S1O0 p w inside
  · subst k
    have same : P864L3194S2O0.box = b := Option.some.inj (sourceP864L3194S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3194S2O0 p w inside
  · subst k
    have same : P864L3194S3O0.box = b := Option.some.inj (sourceP864L3194S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3194S3O0 p w inside
  · subst k
    have same : P864L3194S4O0.box = b := Option.some.inj (sourceP864L3194S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3194S4O0 p w inside
  · subst k
    have same : P864L3194S5O0.box = b := Option.some.inj (sourceP864L3194S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3194S5O0 p w inside
  · subst k
    have same : P864L3194S6O0.box = b := Option.some.inj (sourceP864L3194S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3194S6O0 p w inside
  · subst k
    have same : P864L3220S0O0.box = b := Option.some.inj (sourceP864L3220S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3220S0O0 p w inside
  · subst k
    have same : P864L3220S1O0.box = b := Option.some.inj (sourceP864L3220S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3220S1O0 p w inside
  · subst k
    have same : P864L3239S0O0.box = b := Option.some.inj (sourceP864L3239S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3239S0O0 p w inside
  · subst k
    have same : P864L3239S1O0.box = b := Option.some.inj (sourceP864L3239S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3239S1O0 p w inside
  · subst k
    have same : P864L3239S2O0.box = b := Option.some.inj (sourceP864L3239S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3239S2O0 p w inside
  · subst k
    have same : P864L3755S1O0.box = b := Option.some.inj (sourceP864L3755S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3755S1O0 p w inside
  · subst k
    have same : P864L3755S2O0.box = b := Option.some.inj (sourceP864L3755S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3755S2O0 p w inside
  · subst k
    have same : P864L3755S3O0.box = b := Option.some.inj (sourceP864L3755S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0002.rowP864L3755S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0864Block0002
