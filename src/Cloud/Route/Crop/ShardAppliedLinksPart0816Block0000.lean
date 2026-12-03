import Cloud.Route.Crop.AppliedLinksPart0816Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0816Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((816,1312,0,0),P816L1312S0O0.box),((816,1312,1,0),P816L1312S1O0.box),((816,1312,2,0),P816L1312S2O0.box),((816,2084,0,0),P816L2084S0O0.box),((816,2084,1,0),P816L2084S1O0.box),((816,2084,2,0),P816L2084S2O0.box),((816,2087,0,0),P816L2087S0O0.box),((816,2136,1,0),P816L2136S1O0.box),((816,2140,7,0),P816L2140S7O0.box),((816,2185,1,0),P816L2185S1O0.box),((816,2200,1,0),P816L2200S1O0.box),((816,2201,0,0),P816L2201S0O0.box),((816,2211,0,0),P816L2211S0O0.box),((816,2211,1,0),P816L2211S1O0.box),((816,2225,0,0),P816L2225S0O0.box),((816,2239,1,0),P816L2239S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP816L1312S0O0 : source (816,1312,0,0) = some P816L1312S0O0.box := by decide +kernel
theorem sourceP816L1312S1O0 : source (816,1312,1,0) = some P816L1312S1O0.box := by decide +kernel
theorem sourceP816L1312S2O0 : source (816,1312,2,0) = some P816L1312S2O0.box := by decide +kernel
theorem sourceP816L2084S0O0 : source (816,2084,0,0) = some P816L2084S0O0.box := by decide +kernel
theorem sourceP816L2084S1O0 : source (816,2084,1,0) = some P816L2084S1O0.box := by decide +kernel
theorem sourceP816L2084S2O0 : source (816,2084,2,0) = some P816L2084S2O0.box := by decide +kernel
theorem sourceP816L2087S0O0 : source (816,2087,0,0) = some P816L2087S0O0.box := by decide +kernel
theorem sourceP816L2136S1O0 : source (816,2136,1,0) = some P816L2136S1O0.box := by decide +kernel
theorem sourceP816L2140S7O0 : source (816,2140,7,0) = some P816L2140S7O0.box := by decide +kernel
theorem sourceP816L2185S1O0 : source (816,2185,1,0) = some P816L2185S1O0.box := by decide +kernel
theorem sourceP816L2200S1O0 : source (816,2200,1,0) = some P816L2200S1O0.box := by decide +kernel
theorem sourceP816L2201S0O0 : source (816,2201,0,0) = some P816L2201S0O0.box := by decide +kernel
theorem sourceP816L2211S0O0 : source (816,2211,0,0) = some P816L2211S0O0.box := by decide +kernel
theorem sourceP816L2211S1O0 : source (816,2211,1,0) = some P816L2211S1O0.box := by decide +kernel
theorem sourceP816L2225S0O0 : source (816,2225,0,0) = some P816L2225S0O0.box := by decide +kernel
theorem sourceP816L2239S1O0 : source (816,2239,1,0) = some P816L2239S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (816,1312,0,0) ∨ k = (816,1312,1,0) ∨ k = (816,1312,2,0) ∨ k = (816,2084,0,0) ∨ k = (816,2084,1,0) ∨ k = (816,2084,2,0) ∨ k = (816,2087,0,0) ∨ k = (816,2136,1,0) ∨ k = (816,2140,7,0) ∨ k = (816,2185,1,0) ∨ k = (816,2200,1,0) ∨ k = (816,2201,0,0) ∨ k = (816,2211,0,0) ∨ k = (816,2211,1,0) ∨ k = (816,2225,0,0) ∨ k = (816,2239,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0816.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P816L1312S0O0.box = b := Option.some.inj (sourceP816L1312S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L1312S0O0 p w inside
  · subst k
    have same : P816L1312S1O0.box = b := Option.some.inj (sourceP816L1312S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L1312S1O0 p w inside
  · subst k
    have same : P816L1312S2O0.box = b := Option.some.inj (sourceP816L1312S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L1312S2O0 p w inside
  · subst k
    have same : P816L2084S0O0.box = b := Option.some.inj (sourceP816L2084S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2084S0O0 p w inside
  · subst k
    have same : P816L2084S1O0.box = b := Option.some.inj (sourceP816L2084S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2084S1O0 p w inside
  · subst k
    have same : P816L2084S2O0.box = b := Option.some.inj (sourceP816L2084S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2084S2O0 p w inside
  · subst k
    have same : P816L2087S0O0.box = b := Option.some.inj (sourceP816L2087S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2087S0O0 p w inside
  · subst k
    have same : P816L2136S1O0.box = b := Option.some.inj (sourceP816L2136S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2136S1O0 p w inside
  · subst k
    have same : P816L2140S7O0.box = b := Option.some.inj (sourceP816L2140S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2140S7O0 p w inside
  · subst k
    have same : P816L2185S1O0.box = b := Option.some.inj (sourceP816L2185S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2185S1O0 p w inside
  · subst k
    have same : P816L2200S1O0.box = b := Option.some.inj (sourceP816L2200S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2200S1O0 p w inside
  · subst k
    have same : P816L2201S0O0.box = b := Option.some.inj (sourceP816L2201S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2201S0O0 p w inside
  · subst k
    have same : P816L2211S0O0.box = b := Option.some.inj (sourceP816L2211S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2211S0O0 p w inside
  · subst k
    have same : P816L2211S1O0.box = b := Option.some.inj (sourceP816L2211S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2211S1O0 p w inside
  · subst k
    have same : P816L2225S0O0.box = b := Option.some.inj (sourceP816L2225S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2225S0O0 p w inside
  · subst k
    have same : P816L2239S1O0.box = b := Option.some.inj (sourceP816L2239S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0816Block0000.rowP816L2239S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0816Block0000
