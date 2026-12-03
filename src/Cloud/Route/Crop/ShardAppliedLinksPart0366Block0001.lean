import Cloud.Route.Crop.AppliedLinksPart0366Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,659,2,0),P366L659S2O0.box),((366,716,1,0),P366L716S1O0.box),((366,716,2,0),P366L716S2O0.box),((366,716,3,0),P366L716S3O0.box),((366,778,0,0),P366L778S0O0.box),((366,778,1,0),P366L778S1O0.box),((366,778,2,0),P366L778S2O0.box),((366,942,20,0),P366L942S20O0.box),((366,1829,26,0),P366L1829S26O0.box),((366,2317,2,0),P366L2317S2O0.box),((366,2317,5,0),P366L2317S5O0.box),((366,2317,6,0),P366L2317S6O0.box),((366,2322,7,0),P366L2322S7O0.box),((366,2322,8,0),P366L2322S8O0.box),((366,2324,0,0),P366L2324S0O0.box),((366,2324,1,0),P366L2324S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L659S2O0 : source (366,659,2,0) = some P366L659S2O0.box := by decide +kernel
theorem sourceP366L716S1O0 : source (366,716,1,0) = some P366L716S1O0.box := by decide +kernel
theorem sourceP366L716S2O0 : source (366,716,2,0) = some P366L716S2O0.box := by decide +kernel
theorem sourceP366L716S3O0 : source (366,716,3,0) = some P366L716S3O0.box := by decide +kernel
theorem sourceP366L778S0O0 : source (366,778,0,0) = some P366L778S0O0.box := by decide +kernel
theorem sourceP366L778S1O0 : source (366,778,1,0) = some P366L778S1O0.box := by decide +kernel
theorem sourceP366L778S2O0 : source (366,778,2,0) = some P366L778S2O0.box := by decide +kernel
theorem sourceP366L942S20O0 : source (366,942,20,0) = some P366L942S20O0.box := by decide +kernel
theorem sourceP366L1829S26O0 : source (366,1829,26,0) = some P366L1829S26O0.box := by decide +kernel
theorem sourceP366L2317S2O0 : source (366,2317,2,0) = some P366L2317S2O0.box := by decide +kernel
theorem sourceP366L2317S5O0 : source (366,2317,5,0) = some P366L2317S5O0.box := by decide +kernel
theorem sourceP366L2317S6O0 : source (366,2317,6,0) = some P366L2317S6O0.box := by decide +kernel
theorem sourceP366L2322S7O0 : source (366,2322,7,0) = some P366L2322S7O0.box := by decide +kernel
theorem sourceP366L2322S8O0 : source (366,2322,8,0) = some P366L2322S8O0.box := by decide +kernel
theorem sourceP366L2324S0O0 : source (366,2324,0,0) = some P366L2324S0O0.box := by decide +kernel
theorem sourceP366L2324S1O0 : source (366,2324,1,0) = some P366L2324S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,659,2,0) ∨ k = (366,716,1,0) ∨ k = (366,716,2,0) ∨ k = (366,716,3,0) ∨ k = (366,778,0,0) ∨ k = (366,778,1,0) ∨ k = (366,778,2,0) ∨ k = (366,942,20,0) ∨ k = (366,1829,26,0) ∨ k = (366,2317,2,0) ∨ k = (366,2317,5,0) ∨ k = (366,2317,6,0) ∨ k = (366,2322,7,0) ∨ k = (366,2322,8,0) ∨ k = (366,2324,0,0) ∨ k = (366,2324,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L659S2O0.box = b := Option.some.inj (sourceP366L659S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L659S2O0 p w inside
  · subst k
    have same : P366L716S1O0.box = b := Option.some.inj (sourceP366L716S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L716S1O0 p w inside
  · subst k
    have same : P366L716S2O0.box = b := Option.some.inj (sourceP366L716S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L716S2O0 p w inside
  · subst k
    have same : P366L716S3O0.box = b := Option.some.inj (sourceP366L716S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L716S3O0 p w inside
  · subst k
    have same : P366L778S0O0.box = b := Option.some.inj (sourceP366L778S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L778S0O0 p w inside
  · subst k
    have same : P366L778S1O0.box = b := Option.some.inj (sourceP366L778S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L778S1O0 p w inside
  · subst k
    have same : P366L778S2O0.box = b := Option.some.inj (sourceP366L778S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L778S2O0 p w inside
  · subst k
    have same : P366L942S20O0.box = b := Option.some.inj (sourceP366L942S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L942S20O0 p w inside
  · subst k
    have same : P366L1829S26O0.box = b := Option.some.inj (sourceP366L1829S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L1829S26O0 p w inside
  · subst k
    have same : P366L2317S2O0.box = b := Option.some.inj (sourceP366L2317S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L2317S2O0 p w inside
  · subst k
    have same : P366L2317S5O0.box = b := Option.some.inj (sourceP366L2317S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L2317S5O0 p w inside
  · subst k
    have same : P366L2317S6O0.box = b := Option.some.inj (sourceP366L2317S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L2317S6O0 p w inside
  · subst k
    have same : P366L2322S7O0.box = b := Option.some.inj (sourceP366L2322S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L2322S7O0 p w inside
  · subst k
    have same : P366L2322S8O0.box = b := Option.some.inj (sourceP366L2322S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L2322S8O0 p w inside
  · subst k
    have same : P366L2324S0O0.box = b := Option.some.inj (sourceP366L2324S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L2324S0O0 p w inside
  · subst k
    have same : P366L2324S1O0.box = b := Option.some.inj (sourceP366L2324S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0001.rowP366L2324S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0001
