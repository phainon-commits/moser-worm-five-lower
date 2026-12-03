import Cloud.Route.Crop.AppliedLinksPart0911Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0911Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((911,1704,5,0),P911L1704S5O0.box),((911,1734,0,0),P911L1734S0O0.box),((911,2417,0,0),P911L2417S0O0.box),((911,2417,1,0),P911L2417S1O0.box),((911,2417,2,0),P911L2417S2O0.box),((911,2417,3,0),P911L2417S3O0.box),((911,2417,4,0),P911L2417S4O0.box),((911,2417,5,0),P911L2417S5O0.box),((911,2417,7,0),P911L2417S7O0.box),((911,2429,0,0),P911L2429S0O0.box),((911,2429,1,0),P911L2429S1O0.box),((911,2535,0,0),P911L2535S0O0.box),((911,2535,1,0),P911L2535S1O0.box),((911,2535,2,0),P911L2535S2O0.box),((911,2535,3,0),P911L2535S3O0.box),((911,2535,4,0),P911L2535S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP911L1704S5O0 : source (911,1704,5,0) = some P911L1704S5O0.box := by decide +kernel
theorem sourceP911L1734S0O0 : source (911,1734,0,0) = some P911L1734S0O0.box := by decide +kernel
theorem sourceP911L2417S0O0 : source (911,2417,0,0) = some P911L2417S0O0.box := by decide +kernel
theorem sourceP911L2417S1O0 : source (911,2417,1,0) = some P911L2417S1O0.box := by decide +kernel
theorem sourceP911L2417S2O0 : source (911,2417,2,0) = some P911L2417S2O0.box := by decide +kernel
theorem sourceP911L2417S3O0 : source (911,2417,3,0) = some P911L2417S3O0.box := by decide +kernel
theorem sourceP911L2417S4O0 : source (911,2417,4,0) = some P911L2417S4O0.box := by decide +kernel
theorem sourceP911L2417S5O0 : source (911,2417,5,0) = some P911L2417S5O0.box := by decide +kernel
theorem sourceP911L2417S7O0 : source (911,2417,7,0) = some P911L2417S7O0.box := by decide +kernel
theorem sourceP911L2429S0O0 : source (911,2429,0,0) = some P911L2429S0O0.box := by decide +kernel
theorem sourceP911L2429S1O0 : source (911,2429,1,0) = some P911L2429S1O0.box := by decide +kernel
theorem sourceP911L2535S0O0 : source (911,2535,0,0) = some P911L2535S0O0.box := by decide +kernel
theorem sourceP911L2535S1O0 : source (911,2535,1,0) = some P911L2535S1O0.box := by decide +kernel
theorem sourceP911L2535S2O0 : source (911,2535,2,0) = some P911L2535S2O0.box := by decide +kernel
theorem sourceP911L2535S3O0 : source (911,2535,3,0) = some P911L2535S3O0.box := by decide +kernel
theorem sourceP911L2535S4O0 : source (911,2535,4,0) = some P911L2535S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (911,1704,5,0) ∨ k = (911,1734,0,0) ∨ k = (911,2417,0,0) ∨ k = (911,2417,1,0) ∨ k = (911,2417,2,0) ∨ k = (911,2417,3,0) ∨ k = (911,2417,4,0) ∨ k = (911,2417,5,0) ∨ k = (911,2417,7,0) ∨ k = (911,2429,0,0) ∨ k = (911,2429,1,0) ∨ k = (911,2535,0,0) ∨ k = (911,2535,1,0) ∨ k = (911,2535,2,0) ∨ k = (911,2535,3,0) ∨ k = (911,2535,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0911.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P911L1704S5O0.box = b := Option.some.inj (sourceP911L1704S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L1704S5O0 p w inside
  · subst k
    have same : P911L1734S0O0.box = b := Option.some.inj (sourceP911L1734S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L1734S0O0 p w inside
  · subst k
    have same : P911L2417S0O0.box = b := Option.some.inj (sourceP911L2417S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2417S0O0 p w inside
  · subst k
    have same : P911L2417S1O0.box = b := Option.some.inj (sourceP911L2417S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2417S1O0 p w inside
  · subst k
    have same : P911L2417S2O0.box = b := Option.some.inj (sourceP911L2417S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2417S2O0 p w inside
  · subst k
    have same : P911L2417S3O0.box = b := Option.some.inj (sourceP911L2417S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2417S3O0 p w inside
  · subst k
    have same : P911L2417S4O0.box = b := Option.some.inj (sourceP911L2417S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2417S4O0 p w inside
  · subst k
    have same : P911L2417S5O0.box = b := Option.some.inj (sourceP911L2417S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2417S5O0 p w inside
  · subst k
    have same : P911L2417S7O0.box = b := Option.some.inj (sourceP911L2417S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2417S7O0 p w inside
  · subst k
    have same : P911L2429S0O0.box = b := Option.some.inj (sourceP911L2429S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2429S0O0 p w inside
  · subst k
    have same : P911L2429S1O0.box = b := Option.some.inj (sourceP911L2429S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2429S1O0 p w inside
  · subst k
    have same : P911L2535S0O0.box = b := Option.some.inj (sourceP911L2535S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2535S0O0 p w inside
  · subst k
    have same : P911L2535S1O0.box = b := Option.some.inj (sourceP911L2535S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2535S1O0 p w inside
  · subst k
    have same : P911L2535S2O0.box = b := Option.some.inj (sourceP911L2535S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2535S2O0 p w inside
  · subst k
    have same : P911L2535S3O0.box = b := Option.some.inj (sourceP911L2535S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2535S3O0 p w inside
  · subst k
    have same : P911L2535S4O0.box = b := Option.some.inj (sourceP911L2535S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0001.rowP911L2535S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0911Block0001
