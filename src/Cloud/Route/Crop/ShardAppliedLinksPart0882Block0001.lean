import Cloud.Route.Crop.AppliedLinksPart0882Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0882Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((882,1369,1,0),P882L1369S1O0.box),((882,1679,2,0),P882L1679S2O0.box),((882,1870,1,0),P882L1870S1O0.box),((882,2052,0,0),P882L2052S0O0.box),((882,2065,0,0),P882L2065S0O0.box),((882,2210,2,0),P882L2210S2O0.box),((882,2292,0,0),P882L2292S0O0.box),((882,2298,0,0),P882L2298S0O0.box),((882,2305,0,0),P882L2305S0O0.box),((882,2305,1,0),P882L2305S1O0.box),((882,2311,0,0),P882L2311S0O0.box),((882,2311,1,0),P882L2311S1O0.box),((882,2350,0,0),P882L2350S0O0.box),((882,2636,0,0),P882L2636S0O0.box),((882,2722,3,0),P882L2722S3O0.box),((882,2722,7,0),P882L2722S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP882L1369S1O0 : source (882,1369,1,0) = some P882L1369S1O0.box := by decide +kernel
theorem sourceP882L1679S2O0 : source (882,1679,2,0) = some P882L1679S2O0.box := by decide +kernel
theorem sourceP882L1870S1O0 : source (882,1870,1,0) = some P882L1870S1O0.box := by decide +kernel
theorem sourceP882L2052S0O0 : source (882,2052,0,0) = some P882L2052S0O0.box := by decide +kernel
theorem sourceP882L2065S0O0 : source (882,2065,0,0) = some P882L2065S0O0.box := by decide +kernel
theorem sourceP882L2210S2O0 : source (882,2210,2,0) = some P882L2210S2O0.box := by decide +kernel
theorem sourceP882L2292S0O0 : source (882,2292,0,0) = some P882L2292S0O0.box := by decide +kernel
theorem sourceP882L2298S0O0 : source (882,2298,0,0) = some P882L2298S0O0.box := by decide +kernel
theorem sourceP882L2305S0O0 : source (882,2305,0,0) = some P882L2305S0O0.box := by decide +kernel
theorem sourceP882L2305S1O0 : source (882,2305,1,0) = some P882L2305S1O0.box := by decide +kernel
theorem sourceP882L2311S0O0 : source (882,2311,0,0) = some P882L2311S0O0.box := by decide +kernel
theorem sourceP882L2311S1O0 : source (882,2311,1,0) = some P882L2311S1O0.box := by decide +kernel
theorem sourceP882L2350S0O0 : source (882,2350,0,0) = some P882L2350S0O0.box := by decide +kernel
theorem sourceP882L2636S0O0 : source (882,2636,0,0) = some P882L2636S0O0.box := by decide +kernel
theorem sourceP882L2722S3O0 : source (882,2722,3,0) = some P882L2722S3O0.box := by decide +kernel
theorem sourceP882L2722S7O0 : source (882,2722,7,0) = some P882L2722S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (882,1369,1,0) ∨ k = (882,1679,2,0) ∨ k = (882,1870,1,0) ∨ k = (882,2052,0,0) ∨ k = (882,2065,0,0) ∨ k = (882,2210,2,0) ∨ k = (882,2292,0,0) ∨ k = (882,2298,0,0) ∨ k = (882,2305,0,0) ∨ k = (882,2305,1,0) ∨ k = (882,2311,0,0) ∨ k = (882,2311,1,0) ∨ k = (882,2350,0,0) ∨ k = (882,2636,0,0) ∨ k = (882,2722,3,0) ∨ k = (882,2722,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0882.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P882L1369S1O0.box = b := Option.some.inj (sourceP882L1369S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L1369S1O0 p w inside
  · subst k
    have same : P882L1679S2O0.box = b := Option.some.inj (sourceP882L1679S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L1679S2O0 p w inside
  · subst k
    have same : P882L1870S1O0.box = b := Option.some.inj (sourceP882L1870S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L1870S1O0 p w inside
  · subst k
    have same : P882L2052S0O0.box = b := Option.some.inj (sourceP882L2052S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2052S0O0 p w inside
  · subst k
    have same : P882L2065S0O0.box = b := Option.some.inj (sourceP882L2065S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2065S0O0 p w inside
  · subst k
    have same : P882L2210S2O0.box = b := Option.some.inj (sourceP882L2210S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2210S2O0 p w inside
  · subst k
    have same : P882L2292S0O0.box = b := Option.some.inj (sourceP882L2292S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2292S0O0 p w inside
  · subst k
    have same : P882L2298S0O0.box = b := Option.some.inj (sourceP882L2298S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2298S0O0 p w inside
  · subst k
    have same : P882L2305S0O0.box = b := Option.some.inj (sourceP882L2305S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2305S0O0 p w inside
  · subst k
    have same : P882L2305S1O0.box = b := Option.some.inj (sourceP882L2305S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2305S1O0 p w inside
  · subst k
    have same : P882L2311S0O0.box = b := Option.some.inj (sourceP882L2311S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2311S0O0 p w inside
  · subst k
    have same : P882L2311S1O0.box = b := Option.some.inj (sourceP882L2311S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2311S1O0 p w inside
  · subst k
    have same : P882L2350S0O0.box = b := Option.some.inj (sourceP882L2350S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2350S0O0 p w inside
  · subst k
    have same : P882L2636S0O0.box = b := Option.some.inj (sourceP882L2636S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2636S0O0 p w inside
  · subst k
    have same : P882L2722S3O0.box = b := Option.some.inj (sourceP882L2722S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2722S3O0 p w inside
  · subst k
    have same : P882L2722S7O0.box = b := Option.some.inj (sourceP882L2722S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0001.rowP882L2722S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0882Block0001
