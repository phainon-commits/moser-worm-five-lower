import Cloud.Route.Crop.AppliedLinksPart0768Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,3097,6,0),P768L3097S6O0.box),((768,3250,6,0),P768L3250S6O0.box),((768,3521,0,0),P768L3521S0O0.box),((768,3624,0,0),P768L3624S0O0.box),((768,3624,1,0),P768L3624S1O0.box),((768,3624,2,0),P768L3624S2O0.box),((768,3624,3,0),P768L3624S3O0.box),((768,3624,4,0),P768L3624S4O0.box),((768,3830,0,0),P768L3830S0O0.box),((768,3830,1,0),P768L3830S1O0.box),((768,3830,2,0),P768L3830S2O0.box),((768,3830,3,0),P768L3830S3O0.box),((768,3830,4,0),P768L3830S4O0.box),((768,3846,4,0),P768L3846S4O0.box),((768,3846,5,0),P768L3846S5O0.box),((768,3873,3,0),P768L3873S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L3097S6O0 : source (768,3097,6,0) = some P768L3097S6O0.box := by decide +kernel
theorem sourceP768L3250S6O0 : source (768,3250,6,0) = some P768L3250S6O0.box := by decide +kernel
theorem sourceP768L3521S0O0 : source (768,3521,0,0) = some P768L3521S0O0.box := by decide +kernel
theorem sourceP768L3624S0O0 : source (768,3624,0,0) = some P768L3624S0O0.box := by decide +kernel
theorem sourceP768L3624S1O0 : source (768,3624,1,0) = some P768L3624S1O0.box := by decide +kernel
theorem sourceP768L3624S2O0 : source (768,3624,2,0) = some P768L3624S2O0.box := by decide +kernel
theorem sourceP768L3624S3O0 : source (768,3624,3,0) = some P768L3624S3O0.box := by decide +kernel
theorem sourceP768L3624S4O0 : source (768,3624,4,0) = some P768L3624S4O0.box := by decide +kernel
theorem sourceP768L3830S0O0 : source (768,3830,0,0) = some P768L3830S0O0.box := by decide +kernel
theorem sourceP768L3830S1O0 : source (768,3830,1,0) = some P768L3830S1O0.box := by decide +kernel
theorem sourceP768L3830S2O0 : source (768,3830,2,0) = some P768L3830S2O0.box := by decide +kernel
theorem sourceP768L3830S3O0 : source (768,3830,3,0) = some P768L3830S3O0.box := by decide +kernel
theorem sourceP768L3830S4O0 : source (768,3830,4,0) = some P768L3830S4O0.box := by decide +kernel
theorem sourceP768L3846S4O0 : source (768,3846,4,0) = some P768L3846S4O0.box := by decide +kernel
theorem sourceP768L3846S5O0 : source (768,3846,5,0) = some P768L3846S5O0.box := by decide +kernel
theorem sourceP768L3873S3O0 : source (768,3873,3,0) = some P768L3873S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,3097,6,0) ∨ k = (768,3250,6,0) ∨ k = (768,3521,0,0) ∨ k = (768,3624,0,0) ∨ k = (768,3624,1,0) ∨ k = (768,3624,2,0) ∨ k = (768,3624,3,0) ∨ k = (768,3624,4,0) ∨ k = (768,3830,0,0) ∨ k = (768,3830,1,0) ∨ k = (768,3830,2,0) ∨ k = (768,3830,3,0) ∨ k = (768,3830,4,0) ∨ k = (768,3846,4,0) ∨ k = (768,3846,5,0) ∨ k = (768,3873,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L3097S6O0.box = b := Option.some.inj (sourceP768L3097S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3097S6O0 p w inside
  · subst k
    have same : P768L3250S6O0.box = b := Option.some.inj (sourceP768L3250S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3250S6O0 p w inside
  · subst k
    have same : P768L3521S0O0.box = b := Option.some.inj (sourceP768L3521S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3521S0O0 p w inside
  · subst k
    have same : P768L3624S0O0.box = b := Option.some.inj (sourceP768L3624S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3624S0O0 p w inside
  · subst k
    have same : P768L3624S1O0.box = b := Option.some.inj (sourceP768L3624S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3624S1O0 p w inside
  · subst k
    have same : P768L3624S2O0.box = b := Option.some.inj (sourceP768L3624S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3624S2O0 p w inside
  · subst k
    have same : P768L3624S3O0.box = b := Option.some.inj (sourceP768L3624S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3624S3O0 p w inside
  · subst k
    have same : P768L3624S4O0.box = b := Option.some.inj (sourceP768L3624S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3624S4O0 p w inside
  · subst k
    have same : P768L3830S0O0.box = b := Option.some.inj (sourceP768L3830S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3830S0O0 p w inside
  · subst k
    have same : P768L3830S1O0.box = b := Option.some.inj (sourceP768L3830S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3830S1O0 p w inside
  · subst k
    have same : P768L3830S2O0.box = b := Option.some.inj (sourceP768L3830S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3830S2O0 p w inside
  · subst k
    have same : P768L3830S3O0.box = b := Option.some.inj (sourceP768L3830S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3830S3O0 p w inside
  · subst k
    have same : P768L3830S4O0.box = b := Option.some.inj (sourceP768L3830S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3830S4O0 p w inside
  · subst k
    have same : P768L3846S4O0.box = b := Option.some.inj (sourceP768L3846S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3846S4O0 p w inside
  · subst k
    have same : P768L3846S5O0.box = b := Option.some.inj (sourceP768L3846S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3846S5O0 p w inside
  · subst k
    have same : P768L3873S3O0.box = b := Option.some.inj (sourceP768L3873S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0006.rowP768L3873S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0006
