import Cloud.Route.Crop.AppliedLinksPart0848Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,150,4,0),P848L150S4O0.box),((848,150,5,0),P848L150S5O0.box),((848,153,4,0),P848L153S4O0.box),((848,189,1,0),P848L189S1O0.box),((848,216,1,0),P848L216S1O0.box),((848,243,1,0),P848L243S1O0.box),((848,276,4,0),P848L276S4O0.box),((848,303,0,0),P848L303S0O0.box),((848,309,0,0),P848L309S0O0.box),((848,309,2,0),P848L309S2O0.box),((848,332,1,0),P848L332S1O0.box),((848,356,3,0),P848L356S3O0.box),((848,369,2,0),P848L369S2O0.box),((848,369,3,0),P848L369S3O0.box),((848,372,3,0),P848L372S3O0.box),((848,398,6,0),P848L398S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L150S4O0 : source (848,150,4,0) = some P848L150S4O0.box := by decide +kernel
theorem sourceP848L150S5O0 : source (848,150,5,0) = some P848L150S5O0.box := by decide +kernel
theorem sourceP848L153S4O0 : source (848,153,4,0) = some P848L153S4O0.box := by decide +kernel
theorem sourceP848L189S1O0 : source (848,189,1,0) = some P848L189S1O0.box := by decide +kernel
theorem sourceP848L216S1O0 : source (848,216,1,0) = some P848L216S1O0.box := by decide +kernel
theorem sourceP848L243S1O0 : source (848,243,1,0) = some P848L243S1O0.box := by decide +kernel
theorem sourceP848L276S4O0 : source (848,276,4,0) = some P848L276S4O0.box := by decide +kernel
theorem sourceP848L303S0O0 : source (848,303,0,0) = some P848L303S0O0.box := by decide +kernel
theorem sourceP848L309S0O0 : source (848,309,0,0) = some P848L309S0O0.box := by decide +kernel
theorem sourceP848L309S2O0 : source (848,309,2,0) = some P848L309S2O0.box := by decide +kernel
theorem sourceP848L332S1O0 : source (848,332,1,0) = some P848L332S1O0.box := by decide +kernel
theorem sourceP848L356S3O0 : source (848,356,3,0) = some P848L356S3O0.box := by decide +kernel
theorem sourceP848L369S2O0 : source (848,369,2,0) = some P848L369S2O0.box := by decide +kernel
theorem sourceP848L369S3O0 : source (848,369,3,0) = some P848L369S3O0.box := by decide +kernel
theorem sourceP848L372S3O0 : source (848,372,3,0) = some P848L372S3O0.box := by decide +kernel
theorem sourceP848L398S6O0 : source (848,398,6,0) = some P848L398S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,150,4,0) ∨ k = (848,150,5,0) ∨ k = (848,153,4,0) ∨ k = (848,189,1,0) ∨ k = (848,216,1,0) ∨ k = (848,243,1,0) ∨ k = (848,276,4,0) ∨ k = (848,303,0,0) ∨ k = (848,309,0,0) ∨ k = (848,309,2,0) ∨ k = (848,332,1,0) ∨ k = (848,356,3,0) ∨ k = (848,369,2,0) ∨ k = (848,369,3,0) ∨ k = (848,372,3,0) ∨ k = (848,398,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L150S4O0.box = b := Option.some.inj (sourceP848L150S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L150S4O0 p w inside
  · subst k
    have same : P848L150S5O0.box = b := Option.some.inj (sourceP848L150S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L150S5O0 p w inside
  · subst k
    have same : P848L153S4O0.box = b := Option.some.inj (sourceP848L153S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L153S4O0 p w inside
  · subst k
    have same : P848L189S1O0.box = b := Option.some.inj (sourceP848L189S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L189S1O0 p w inside
  · subst k
    have same : P848L216S1O0.box = b := Option.some.inj (sourceP848L216S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L216S1O0 p w inside
  · subst k
    have same : P848L243S1O0.box = b := Option.some.inj (sourceP848L243S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L243S1O0 p w inside
  · subst k
    have same : P848L276S4O0.box = b := Option.some.inj (sourceP848L276S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L276S4O0 p w inside
  · subst k
    have same : P848L303S0O0.box = b := Option.some.inj (sourceP848L303S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L303S0O0 p w inside
  · subst k
    have same : P848L309S0O0.box = b := Option.some.inj (sourceP848L309S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L309S0O0 p w inside
  · subst k
    have same : P848L309S2O0.box = b := Option.some.inj (sourceP848L309S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L309S2O0 p w inside
  · subst k
    have same : P848L332S1O0.box = b := Option.some.inj (sourceP848L332S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L332S1O0 p w inside
  · subst k
    have same : P848L356S3O0.box = b := Option.some.inj (sourceP848L356S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L356S3O0 p w inside
  · subst k
    have same : P848L369S2O0.box = b := Option.some.inj (sourceP848L369S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L369S2O0 p w inside
  · subst k
    have same : P848L369S3O0.box = b := Option.some.inj (sourceP848L369S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L369S3O0 p w inside
  · subst k
    have same : P848L372S3O0.box = b := Option.some.inj (sourceP848L372S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L372S3O0 p w inside
  · subst k
    have same : P848L398S6O0.box = b := Option.some.inj (sourceP848L398S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0000.rowP848L398S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0000
