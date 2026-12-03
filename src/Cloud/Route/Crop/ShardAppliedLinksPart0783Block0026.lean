import Cloud.Route.Crop.AppliedLinksPart0783Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,2308,0,0),P783L2308S0O0.box),((783,2310,1,0),P783L2310S1O0.box),((783,2310,3,0),P783L2310S3O0.box),((783,2312,12,0),P783L2312S12O0.box),((783,2315,0,0),P783L2315S0O0.box),((783,2315,7,0),P783L2315S7O0.box),((783,2322,7,0),P783L2322S7O0.box),((783,2322,8,0),P783L2322S8O0.box),((783,2324,3,0),P783L2324S3O0.box),((783,2324,5,0),P783L2324S5O0.box),((783,2324,10,0),P783L2324S10O0.box),((783,2325,0,0),P783L2325S0O0.box),((783,2329,10,0),P783L2329S10O0.box),((783,2330,8,0),P783L2330S8O0.box),((783,2330,12,0),P783L2330S12O0.box),((783,2334,4,0),P783L2334S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L2308S0O0 : source (783,2308,0,0) = some P783L2308S0O0.box := by decide +kernel
theorem sourceP783L2310S1O0 : source (783,2310,1,0) = some P783L2310S1O0.box := by decide +kernel
theorem sourceP783L2310S3O0 : source (783,2310,3,0) = some P783L2310S3O0.box := by decide +kernel
theorem sourceP783L2312S12O0 : source (783,2312,12,0) = some P783L2312S12O0.box := by decide +kernel
theorem sourceP783L2315S0O0 : source (783,2315,0,0) = some P783L2315S0O0.box := by decide +kernel
theorem sourceP783L2315S7O0 : source (783,2315,7,0) = some P783L2315S7O0.box := by decide +kernel
theorem sourceP783L2322S7O0 : source (783,2322,7,0) = some P783L2322S7O0.box := by decide +kernel
theorem sourceP783L2322S8O0 : source (783,2322,8,0) = some P783L2322S8O0.box := by decide +kernel
theorem sourceP783L2324S3O0 : source (783,2324,3,0) = some P783L2324S3O0.box := by decide +kernel
theorem sourceP783L2324S5O0 : source (783,2324,5,0) = some P783L2324S5O0.box := by decide +kernel
theorem sourceP783L2324S10O0 : source (783,2324,10,0) = some P783L2324S10O0.box := by decide +kernel
theorem sourceP783L2325S0O0 : source (783,2325,0,0) = some P783L2325S0O0.box := by decide +kernel
theorem sourceP783L2329S10O0 : source (783,2329,10,0) = some P783L2329S10O0.box := by decide +kernel
theorem sourceP783L2330S8O0 : source (783,2330,8,0) = some P783L2330S8O0.box := by decide +kernel
theorem sourceP783L2330S12O0 : source (783,2330,12,0) = some P783L2330S12O0.box := by decide +kernel
theorem sourceP783L2334S4O0 : source (783,2334,4,0) = some P783L2334S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,2308,0,0) ∨ k = (783,2310,1,0) ∨ k = (783,2310,3,0) ∨ k = (783,2312,12,0) ∨ k = (783,2315,0,0) ∨ k = (783,2315,7,0) ∨ k = (783,2322,7,0) ∨ k = (783,2322,8,0) ∨ k = (783,2324,3,0) ∨ k = (783,2324,5,0) ∨ k = (783,2324,10,0) ∨ k = (783,2325,0,0) ∨ k = (783,2329,10,0) ∨ k = (783,2330,8,0) ∨ k = (783,2330,12,0) ∨ k = (783,2334,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L2308S0O0.box = b := Option.some.inj (sourceP783L2308S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2308S0O0 p w inside
  · subst k
    have same : P783L2310S1O0.box = b := Option.some.inj (sourceP783L2310S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2310S1O0 p w inside
  · subst k
    have same : P783L2310S3O0.box = b := Option.some.inj (sourceP783L2310S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2310S3O0 p w inside
  · subst k
    have same : P783L2312S12O0.box = b := Option.some.inj (sourceP783L2312S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2312S12O0 p w inside
  · subst k
    have same : P783L2315S0O0.box = b := Option.some.inj (sourceP783L2315S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2315S0O0 p w inside
  · subst k
    have same : P783L2315S7O0.box = b := Option.some.inj (sourceP783L2315S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2315S7O0 p w inside
  · subst k
    have same : P783L2322S7O0.box = b := Option.some.inj (sourceP783L2322S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2322S7O0 p w inside
  · subst k
    have same : P783L2322S8O0.box = b := Option.some.inj (sourceP783L2322S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2322S8O0 p w inside
  · subst k
    have same : P783L2324S3O0.box = b := Option.some.inj (sourceP783L2324S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2324S3O0 p w inside
  · subst k
    have same : P783L2324S5O0.box = b := Option.some.inj (sourceP783L2324S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2324S5O0 p w inside
  · subst k
    have same : P783L2324S10O0.box = b := Option.some.inj (sourceP783L2324S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2324S10O0 p w inside
  · subst k
    have same : P783L2325S0O0.box = b := Option.some.inj (sourceP783L2325S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2325S0O0 p w inside
  · subst k
    have same : P783L2329S10O0.box = b := Option.some.inj (sourceP783L2329S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2329S10O0 p w inside
  · subst k
    have same : P783L2330S8O0.box = b := Option.some.inj (sourceP783L2330S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2330S8O0 p w inside
  · subst k
    have same : P783L2330S12O0.box = b := Option.some.inj (sourceP783L2330S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2330S12O0 p w inside
  · subst k
    have same : P783L2334S4O0.box = b := Option.some.inj (sourceP783L2334S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0026.rowP783L2334S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0026
