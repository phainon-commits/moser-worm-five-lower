import Cloud.Route.Crop.AppliedLinksPart0609Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0609Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((609,835,1,0),P609L835S1O0.box),((609,835,2,0),P609L835S2O0.box),((609,847,2,0),P609L847S2O0.box),((609,926,0,0),P609L926S0O0.box),((609,1096,0,0),P609L1096S0O0.box),((609,1096,1,0),P609L1096S1O0.box),((609,1096,2,0),P609L1096S2O0.box),((609,1134,0,0),P609L1134S0O0.box),((609,1140,0,0),P609L1140S0O0.box),((609,1183,1,0),P609L1183S1O0.box),((609,1198,0,0),P609L1198S0O0.box),((609,1198,1,0),P609L1198S1O0.box),((609,1219,1,0),P609L1219S1O0.box),((609,1242,0,0),P609L1242S0O0.box),((609,1250,0,0),P609L1250S0O0.box),((609,1367,0,0),P609L1367S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP609L835S1O0 : source (609,835,1,0) = some P609L835S1O0.box := by decide +kernel
theorem sourceP609L835S2O0 : source (609,835,2,0) = some P609L835S2O0.box := by decide +kernel
theorem sourceP609L847S2O0 : source (609,847,2,0) = some P609L847S2O0.box := by decide +kernel
theorem sourceP609L926S0O0 : source (609,926,0,0) = some P609L926S0O0.box := by decide +kernel
theorem sourceP609L1096S0O0 : source (609,1096,0,0) = some P609L1096S0O0.box := by decide +kernel
theorem sourceP609L1096S1O0 : source (609,1096,1,0) = some P609L1096S1O0.box := by decide +kernel
theorem sourceP609L1096S2O0 : source (609,1096,2,0) = some P609L1096S2O0.box := by decide +kernel
theorem sourceP609L1134S0O0 : source (609,1134,0,0) = some P609L1134S0O0.box := by decide +kernel
theorem sourceP609L1140S0O0 : source (609,1140,0,0) = some P609L1140S0O0.box := by decide +kernel
theorem sourceP609L1183S1O0 : source (609,1183,1,0) = some P609L1183S1O0.box := by decide +kernel
theorem sourceP609L1198S0O0 : source (609,1198,0,0) = some P609L1198S0O0.box := by decide +kernel
theorem sourceP609L1198S1O0 : source (609,1198,1,0) = some P609L1198S1O0.box := by decide +kernel
theorem sourceP609L1219S1O0 : source (609,1219,1,0) = some P609L1219S1O0.box := by decide +kernel
theorem sourceP609L1242S0O0 : source (609,1242,0,0) = some P609L1242S0O0.box := by decide +kernel
theorem sourceP609L1250S0O0 : source (609,1250,0,0) = some P609L1250S0O0.box := by decide +kernel
theorem sourceP609L1367S0O0 : source (609,1367,0,0) = some P609L1367S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (609,835,1,0) ∨ k = (609,835,2,0) ∨ k = (609,847,2,0) ∨ k = (609,926,0,0) ∨ k = (609,1096,0,0) ∨ k = (609,1096,1,0) ∨ k = (609,1096,2,0) ∨ k = (609,1134,0,0) ∨ k = (609,1140,0,0) ∨ k = (609,1183,1,0) ∨ k = (609,1198,0,0) ∨ k = (609,1198,1,0) ∨ k = (609,1219,1,0) ∨ k = (609,1242,0,0) ∨ k = (609,1250,0,0) ∨ k = (609,1367,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0609.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P609L835S1O0.box = b := Option.some.inj (sourceP609L835S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L835S1O0 p w inside
  · subst k
    have same : P609L835S2O0.box = b := Option.some.inj (sourceP609L835S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L835S2O0 p w inside
  · subst k
    have same : P609L847S2O0.box = b := Option.some.inj (sourceP609L847S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L847S2O0 p w inside
  · subst k
    have same : P609L926S0O0.box = b := Option.some.inj (sourceP609L926S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L926S0O0 p w inside
  · subst k
    have same : P609L1096S0O0.box = b := Option.some.inj (sourceP609L1096S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1096S0O0 p w inside
  · subst k
    have same : P609L1096S1O0.box = b := Option.some.inj (sourceP609L1096S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1096S1O0 p w inside
  · subst k
    have same : P609L1096S2O0.box = b := Option.some.inj (sourceP609L1096S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1096S2O0 p w inside
  · subst k
    have same : P609L1134S0O0.box = b := Option.some.inj (sourceP609L1134S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1134S0O0 p w inside
  · subst k
    have same : P609L1140S0O0.box = b := Option.some.inj (sourceP609L1140S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1140S0O0 p w inside
  · subst k
    have same : P609L1183S1O0.box = b := Option.some.inj (sourceP609L1183S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1183S1O0 p w inside
  · subst k
    have same : P609L1198S0O0.box = b := Option.some.inj (sourceP609L1198S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1198S0O0 p w inside
  · subst k
    have same : P609L1198S1O0.box = b := Option.some.inj (sourceP609L1198S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1198S1O0 p w inside
  · subst k
    have same : P609L1219S1O0.box = b := Option.some.inj (sourceP609L1219S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1219S1O0 p w inside
  · subst k
    have same : P609L1242S0O0.box = b := Option.some.inj (sourceP609L1242S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1242S0O0 p w inside
  · subst k
    have same : P609L1250S0O0.box = b := Option.some.inj (sourceP609L1250S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1250S0O0 p w inside
  · subst k
    have same : P609L1367S0O0.box = b := Option.some.inj (sourceP609L1367S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0001.rowP609L1367S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0609Block0001
