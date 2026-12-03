import Cloud.Route.Crop.AppliedLinksPart0366Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,26,0,0),P366L26S0O0.box),((366,26,1,0),P366L26S1O0.box),((366,27,0,0),P366L27S0O0.box),((366,27,1,0),P366L27S1O0.box),((366,56,0,0),P366L56S0O0.box),((366,191,0,0),P366L191S0O0.box),((366,483,0,0),P366L483S0O0.box),((366,483,1,0),P366L483S1O0.box),((366,544,1,0),P366L544S1O0.box),((366,544,2,0),P366L544S2O0.box),((366,637,0,0),P366L637S0O0.box),((366,637,1,0),P366L637S1O0.box),((366,637,2,0),P366L637S2O0.box),((366,637,3,0),P366L637S3O0.box),((366,637,5,0),P366L637S5O0.box),((366,659,0,0),P366L659S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L26S0O0 : source (366,26,0,0) = some P366L26S0O0.box := by decide +kernel
theorem sourceP366L26S1O0 : source (366,26,1,0) = some P366L26S1O0.box := by decide +kernel
theorem sourceP366L27S0O0 : source (366,27,0,0) = some P366L27S0O0.box := by decide +kernel
theorem sourceP366L27S1O0 : source (366,27,1,0) = some P366L27S1O0.box := by decide +kernel
theorem sourceP366L56S0O0 : source (366,56,0,0) = some P366L56S0O0.box := by decide +kernel
theorem sourceP366L191S0O0 : source (366,191,0,0) = some P366L191S0O0.box := by decide +kernel
theorem sourceP366L483S0O0 : source (366,483,0,0) = some P366L483S0O0.box := by decide +kernel
theorem sourceP366L483S1O0 : source (366,483,1,0) = some P366L483S1O0.box := by decide +kernel
theorem sourceP366L544S1O0 : source (366,544,1,0) = some P366L544S1O0.box := by decide +kernel
theorem sourceP366L544S2O0 : source (366,544,2,0) = some P366L544S2O0.box := by decide +kernel
theorem sourceP366L637S0O0 : source (366,637,0,0) = some P366L637S0O0.box := by decide +kernel
theorem sourceP366L637S1O0 : source (366,637,1,0) = some P366L637S1O0.box := by decide +kernel
theorem sourceP366L637S2O0 : source (366,637,2,0) = some P366L637S2O0.box := by decide +kernel
theorem sourceP366L637S3O0 : source (366,637,3,0) = some P366L637S3O0.box := by decide +kernel
theorem sourceP366L637S5O0 : source (366,637,5,0) = some P366L637S5O0.box := by decide +kernel
theorem sourceP366L659S0O0 : source (366,659,0,0) = some P366L659S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,26,0,0) ∨ k = (366,26,1,0) ∨ k = (366,27,0,0) ∨ k = (366,27,1,0) ∨ k = (366,56,0,0) ∨ k = (366,191,0,0) ∨ k = (366,483,0,0) ∨ k = (366,483,1,0) ∨ k = (366,544,1,0) ∨ k = (366,544,2,0) ∨ k = (366,637,0,0) ∨ k = (366,637,1,0) ∨ k = (366,637,2,0) ∨ k = (366,637,3,0) ∨ k = (366,637,5,0) ∨ k = (366,659,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L26S0O0.box = b := Option.some.inj (sourceP366L26S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L26S0O0 p w inside
  · subst k
    have same : P366L26S1O0.box = b := Option.some.inj (sourceP366L26S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L26S1O0 p w inside
  · subst k
    have same : P366L27S0O0.box = b := Option.some.inj (sourceP366L27S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L27S0O0 p w inside
  · subst k
    have same : P366L27S1O0.box = b := Option.some.inj (sourceP366L27S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L27S1O0 p w inside
  · subst k
    have same : P366L56S0O0.box = b := Option.some.inj (sourceP366L56S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L56S0O0 p w inside
  · subst k
    have same : P366L191S0O0.box = b := Option.some.inj (sourceP366L191S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L191S0O0 p w inside
  · subst k
    have same : P366L483S0O0.box = b := Option.some.inj (sourceP366L483S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L483S0O0 p w inside
  · subst k
    have same : P366L483S1O0.box = b := Option.some.inj (sourceP366L483S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L483S1O0 p w inside
  · subst k
    have same : P366L544S1O0.box = b := Option.some.inj (sourceP366L544S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L544S1O0 p w inside
  · subst k
    have same : P366L544S2O0.box = b := Option.some.inj (sourceP366L544S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L544S2O0 p w inside
  · subst k
    have same : P366L637S0O0.box = b := Option.some.inj (sourceP366L637S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L637S0O0 p w inside
  · subst k
    have same : P366L637S1O0.box = b := Option.some.inj (sourceP366L637S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L637S1O0 p w inside
  · subst k
    have same : P366L637S2O0.box = b := Option.some.inj (sourceP366L637S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L637S2O0 p w inside
  · subst k
    have same : P366L637S3O0.box = b := Option.some.inj (sourceP366L637S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L637S3O0 p w inside
  · subst k
    have same : P366L637S5O0.box = b := Option.some.inj (sourceP366L637S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L637S5O0 p w inside
  · subst k
    have same : P366L659S0O0.box = b := Option.some.inj (sourceP366L659S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0000.rowP366L659S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0000
