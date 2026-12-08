import Cloud.Route.Crop.AppliedLinksPart0882Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0882Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((882,120,0,0),P882L120S0O0.box),((882,120,1,0),P882L120S1O0.box),((882,120,2,0),P882L120S2O0.box),((882,133,2,0),P882L133S2O0.box),((882,147,0,0),P882L147S0O0.box),((882,147,1,0),P882L147S1O0.box),((882,162,0,0),P882L162S0O0.box),((882,162,1,0),P882L162S1O0.box),((882,314,2,0),P882L314S2O0.box),((882,958,1,0),P882L958S1O0.box),((882,958,3,0),P882L958S3O0.box),((882,958,4,0),P882L958S4O0.box),((882,958,5,0),P882L958S5O0.box),((882,958,6,0),P882L958S6O0.box),((882,971,0,0),P882L971S0O0.box),((882,1121,0,0),P882L1121S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP882L120S0O0 : source (882,120,0,0) = some P882L120S0O0.box := by decide +kernel
theorem sourceP882L120S1O0 : source (882,120,1,0) = some P882L120S1O0.box := by decide +kernel
theorem sourceP882L120S2O0 : source (882,120,2,0) = some P882L120S2O0.box := by decide +kernel
theorem sourceP882L133S2O0 : source (882,133,2,0) = some P882L133S2O0.box := by decide +kernel
theorem sourceP882L147S0O0 : source (882,147,0,0) = some P882L147S0O0.box := by decide +kernel
theorem sourceP882L147S1O0 : source (882,147,1,0) = some P882L147S1O0.box := by decide +kernel
theorem sourceP882L162S0O0 : source (882,162,0,0) = some P882L162S0O0.box := by decide +kernel
theorem sourceP882L162S1O0 : source (882,162,1,0) = some P882L162S1O0.box := by decide +kernel
theorem sourceP882L314S2O0 : source (882,314,2,0) = some P882L314S2O0.box := by decide +kernel
theorem sourceP882L958S1O0 : source (882,958,1,0) = some P882L958S1O0.box := by decide +kernel
theorem sourceP882L958S3O0 : source (882,958,3,0) = some P882L958S3O0.box := by decide +kernel
theorem sourceP882L958S4O0 : source (882,958,4,0) = some P882L958S4O0.box := by decide +kernel
theorem sourceP882L958S5O0 : source (882,958,5,0) = some P882L958S5O0.box := by decide +kernel
theorem sourceP882L958S6O0 : source (882,958,6,0) = some P882L958S6O0.box := by decide +kernel
theorem sourceP882L971S0O0 : source (882,971,0,0) = some P882L971S0O0.box := by decide +kernel
theorem sourceP882L1121S0O0 : source (882,1121,0,0) = some P882L1121S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (882,120,0,0) ∨ k = (882,120,1,0) ∨ k = (882,120,2,0) ∨ k = (882,133,2,0) ∨ k = (882,147,0,0) ∨ k = (882,147,1,0) ∨ k = (882,162,0,0) ∨ k = (882,162,1,0) ∨ k = (882,314,2,0) ∨ k = (882,958,1,0) ∨ k = (882,958,3,0) ∨ k = (882,958,4,0) ∨ k = (882,958,5,0) ∨ k = (882,958,6,0) ∨ k = (882,971,0,0) ∨ k = (882,1121,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0882.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P882L120S0O0.box = b := Option.some.inj (sourceP882L120S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L120S0O0 p w inside
  · subst k
    have same : P882L120S1O0.box = b := Option.some.inj (sourceP882L120S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L120S1O0 p w inside
  · subst k
    have same : P882L120S2O0.box = b := Option.some.inj (sourceP882L120S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L120S2O0 p w inside
  · subst k
    have same : P882L133S2O0.box = b := Option.some.inj (sourceP882L133S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L133S2O0 p w inside
  · subst k
    have same : P882L147S0O0.box = b := Option.some.inj (sourceP882L147S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L147S0O0 p w inside
  · subst k
    have same : P882L147S1O0.box = b := Option.some.inj (sourceP882L147S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L147S1O0 p w inside
  · subst k
    have same : P882L162S0O0.box = b := Option.some.inj (sourceP882L162S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L162S0O0 p w inside
  · subst k
    have same : P882L162S1O0.box = b := Option.some.inj (sourceP882L162S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L162S1O0 p w inside
  · subst k
    have same : P882L314S2O0.box = b := Option.some.inj (sourceP882L314S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L314S2O0 p w inside
  · subst k
    have same : P882L958S1O0.box = b := Option.some.inj (sourceP882L958S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L958S1O0 p w inside
  · subst k
    have same : P882L958S3O0.box = b := Option.some.inj (sourceP882L958S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L958S3O0 p w inside
  · subst k
    have same : P882L958S4O0.box = b := Option.some.inj (sourceP882L958S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L958S4O0 p w inside
  · subst k
    have same : P882L958S5O0.box = b := Option.some.inj (sourceP882L958S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L958S5O0 p w inside
  · subst k
    have same : P882L958S6O0.box = b := Option.some.inj (sourceP882L958S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L958S6O0 p w inside
  · subst k
    have same : P882L971S0O0.box = b := Option.some.inj (sourceP882L971S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L971S0O0 p w inside
  · subst k
    have same : P882L1121S0O0.box = b := Option.some.inj (sourceP882L1121S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0000.rowP882L1121S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0882Block0000
