import Cloud.Route.Crop.AppliedLinksPart0402Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0402Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((402,596,0,0),P402L596S0O0.box),((402,596,1,0),P402L596S1O0.box),((402,598,1,0),P402L598S1O0.box),((402,598,2,0),P402L598S2O0.box),((402,598,3,0),P402L598S3O0.box),((402,598,4,0),P402L598S4O0.box),((402,598,5,0),P402L598S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP402L596S0O0 : source (402,596,0,0) = some P402L596S0O0.box := by decide +kernel
theorem sourceP402L596S1O0 : source (402,596,1,0) = some P402L596S1O0.box := by decide +kernel
theorem sourceP402L598S1O0 : source (402,598,1,0) = some P402L598S1O0.box := by decide +kernel
theorem sourceP402L598S2O0 : source (402,598,2,0) = some P402L598S2O0.box := by decide +kernel
theorem sourceP402L598S3O0 : source (402,598,3,0) = some P402L598S3O0.box := by decide +kernel
theorem sourceP402L598S4O0 : source (402,598,4,0) = some P402L598S4O0.box := by decide +kernel
theorem sourceP402L598S5O0 : source (402,598,5,0) = some P402L598S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (402,596,0,0) ∨ k = (402,596,1,0) ∨ k = (402,598,1,0) ∨ k = (402,598,2,0) ∨ k = (402,598,3,0) ∨ k = (402,598,4,0) ∨ k = (402,598,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0402.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst k
    have same : P402L596S0O0.box = b := Option.some.inj (sourceP402L596S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0402Block0000.rowP402L596S0O0 p w inside
  · subst k
    have same : P402L596S1O0.box = b := Option.some.inj (sourceP402L596S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0402Block0000.rowP402L596S1O0 p w inside
  · subst k
    have same : P402L598S1O0.box = b := Option.some.inj (sourceP402L598S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0402Block0000.rowP402L598S1O0 p w inside
  · subst k
    have same : P402L598S2O0.box = b := Option.some.inj (sourceP402L598S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0402Block0000.rowP402L598S2O0 p w inside
  · subst k
    have same : P402L598S3O0.box = b := Option.some.inj (sourceP402L598S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0402Block0000.rowP402L598S3O0 p w inside
  · subst k
    have same : P402L598S4O0.box = b := Option.some.inj (sourceP402L598S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0402Block0000.rowP402L598S4O0 p w inside
  · subst k
    have same : P402L598S5O0.box = b := Option.some.inj (sourceP402L598S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0402Block0000.rowP402L598S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0402Block0000
