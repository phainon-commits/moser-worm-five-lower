import Cloud.Route.Crop.AppliedLinksPart0593Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,2275,0,0),P593L2275S0O0.box),((593,2275,1,0),P593L2275S1O0.box),((593,2322,0,0),P593L2322S0O0.box),((593,2322,1,0),P593L2322S1O0.box),((593,2322,3,0),P593L2322S3O0.box),((593,2322,7,0),P593L2322S7O0.box),((593,2340,0,0),P593L2340S0O0.box),((593,2340,4,0),P593L2340S4O0.box),((593,2340,5,0),P593L2340S5O0.box),((593,2341,5,0),P593L2341S5O0.box),((593,2359,5,0),P593L2359S5O0.box),((593,2359,6,0),P593L2359S6O0.box),((593,2379,1,0),P593L2379S1O0.box),((593,2380,0,0),P593L2380S0O0.box),((593,2380,1,0),P593L2380S1O0.box),((593,2381,0,0),P593L2381S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L2275S0O0 : source (593,2275,0,0) = some P593L2275S0O0.box := by decide +kernel
theorem sourceP593L2275S1O0 : source (593,2275,1,0) = some P593L2275S1O0.box := by decide +kernel
theorem sourceP593L2322S0O0 : source (593,2322,0,0) = some P593L2322S0O0.box := by decide +kernel
theorem sourceP593L2322S1O0 : source (593,2322,1,0) = some P593L2322S1O0.box := by decide +kernel
theorem sourceP593L2322S3O0 : source (593,2322,3,0) = some P593L2322S3O0.box := by decide +kernel
theorem sourceP593L2322S7O0 : source (593,2322,7,0) = some P593L2322S7O0.box := by decide +kernel
theorem sourceP593L2340S0O0 : source (593,2340,0,0) = some P593L2340S0O0.box := by decide +kernel
theorem sourceP593L2340S4O0 : source (593,2340,4,0) = some P593L2340S4O0.box := by decide +kernel
theorem sourceP593L2340S5O0 : source (593,2340,5,0) = some P593L2340S5O0.box := by decide +kernel
theorem sourceP593L2341S5O0 : source (593,2341,5,0) = some P593L2341S5O0.box := by decide +kernel
theorem sourceP593L2359S5O0 : source (593,2359,5,0) = some P593L2359S5O0.box := by decide +kernel
theorem sourceP593L2359S6O0 : source (593,2359,6,0) = some P593L2359S6O0.box := by decide +kernel
theorem sourceP593L2379S1O0 : source (593,2379,1,0) = some P593L2379S1O0.box := by decide +kernel
theorem sourceP593L2380S0O0 : source (593,2380,0,0) = some P593L2380S0O0.box := by decide +kernel
theorem sourceP593L2380S1O0 : source (593,2380,1,0) = some P593L2380S1O0.box := by decide +kernel
theorem sourceP593L2381S0O0 : source (593,2381,0,0) = some P593L2381S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,2275,0,0) ∨ k = (593,2275,1,0) ∨ k = (593,2322,0,0) ∨ k = (593,2322,1,0) ∨ k = (593,2322,3,0) ∨ k = (593,2322,7,0) ∨ k = (593,2340,0,0) ∨ k = (593,2340,4,0) ∨ k = (593,2340,5,0) ∨ k = (593,2341,5,0) ∨ k = (593,2359,5,0) ∨ k = (593,2359,6,0) ∨ k = (593,2379,1,0) ∨ k = (593,2380,0,0) ∨ k = (593,2380,1,0) ∨ k = (593,2381,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P593L2275S0O0.box = b := Option.some.inj (sourceP593L2275S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2275S0O0 p w inside
  · subst k
    have same : P593L2275S1O0.box = b := Option.some.inj (sourceP593L2275S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2275S1O0 p w inside
  · subst k
    have same : P593L2322S0O0.box = b := Option.some.inj (sourceP593L2322S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2322S0O0 p w inside
  · subst k
    have same : P593L2322S1O0.box = b := Option.some.inj (sourceP593L2322S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2322S1O0 p w inside
  · subst k
    have same : P593L2322S3O0.box = b := Option.some.inj (sourceP593L2322S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2322S3O0 p w inside
  · subst k
    have same : P593L2322S7O0.box = b := Option.some.inj (sourceP593L2322S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2322S7O0 p w inside
  · subst k
    have same : P593L2340S0O0.box = b := Option.some.inj (sourceP593L2340S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2340S0O0 p w inside
  · subst k
    have same : P593L2340S4O0.box = b := Option.some.inj (sourceP593L2340S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2340S4O0 p w inside
  · subst k
    have same : P593L2340S5O0.box = b := Option.some.inj (sourceP593L2340S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2340S5O0 p w inside
  · subst k
    have same : P593L2341S5O0.box = b := Option.some.inj (sourceP593L2341S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2341S5O0 p w inside
  · subst k
    have same : P593L2359S5O0.box = b := Option.some.inj (sourceP593L2359S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2359S5O0 p w inside
  · subst k
    have same : P593L2359S6O0.box = b := Option.some.inj (sourceP593L2359S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2359S6O0 p w inside
  · subst k
    have same : P593L2379S1O0.box = b := Option.some.inj (sourceP593L2379S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2379S1O0 p w inside
  · subst k
    have same : P593L2380S0O0.box = b := Option.some.inj (sourceP593L2380S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2380S0O0 p w inside
  · subst k
    have same : P593L2380S1O0.box = b := Option.some.inj (sourceP593L2380S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2380S1O0 p w inside
  · subst k
    have same : P593L2381S0O0.box = b := Option.some.inj (sourceP593L2381S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0009.rowP593L2381S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0009
