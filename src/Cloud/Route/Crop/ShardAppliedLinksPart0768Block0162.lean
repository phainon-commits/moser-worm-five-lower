import Cloud.Route.Crop.AppliedLinksPart0768Block0162
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0162
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27797,4,0),P768L27797S4O0.box),((768,27797,5,0),P768L27797S5O0.box),((768,27797,6,0),P768L27797S6O0.box),((768,27809,1,0),P768L27809S1O0.box),((768,27809,2,0),P768L27809S2O0.box),((768,27811,1,0),P768L27811S1O0.box),((768,27811,2,0),P768L27811S2O0.box),((768,27822,0,0),P768L27822S0O0.box),((768,27822,1,0),P768L27822S1O0.box),((768,27823,0,0),P768L27823S0O0.box),((768,27824,0,0),P768L27824S0O0.box),((768,27824,1,0),P768L27824S1O0.box),((768,27950,0,0),P768L27950S0O0.box),((768,27950,1,0),P768L27950S1O0.box),((768,27950,2,0),P768L27950S2O0.box),((768,27950,3,0),P768L27950S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27797S4O0 : source (768,27797,4,0) = some P768L27797S4O0.box := by decide +kernel
theorem sourceP768L27797S5O0 : source (768,27797,5,0) = some P768L27797S5O0.box := by decide +kernel
theorem sourceP768L27797S6O0 : source (768,27797,6,0) = some P768L27797S6O0.box := by decide +kernel
theorem sourceP768L27809S1O0 : source (768,27809,1,0) = some P768L27809S1O0.box := by decide +kernel
theorem sourceP768L27809S2O0 : source (768,27809,2,0) = some P768L27809S2O0.box := by decide +kernel
theorem sourceP768L27811S1O0 : source (768,27811,1,0) = some P768L27811S1O0.box := by decide +kernel
theorem sourceP768L27811S2O0 : source (768,27811,2,0) = some P768L27811S2O0.box := by decide +kernel
theorem sourceP768L27822S0O0 : source (768,27822,0,0) = some P768L27822S0O0.box := by decide +kernel
theorem sourceP768L27822S1O0 : source (768,27822,1,0) = some P768L27822S1O0.box := by decide +kernel
theorem sourceP768L27823S0O0 : source (768,27823,0,0) = some P768L27823S0O0.box := by decide +kernel
theorem sourceP768L27824S0O0 : source (768,27824,0,0) = some P768L27824S0O0.box := by decide +kernel
theorem sourceP768L27824S1O0 : source (768,27824,1,0) = some P768L27824S1O0.box := by decide +kernel
theorem sourceP768L27950S0O0 : source (768,27950,0,0) = some P768L27950S0O0.box := by decide +kernel
theorem sourceP768L27950S1O0 : source (768,27950,1,0) = some P768L27950S1O0.box := by decide +kernel
theorem sourceP768L27950S2O0 : source (768,27950,2,0) = some P768L27950S2O0.box := by decide +kernel
theorem sourceP768L27950S3O0 : source (768,27950,3,0) = some P768L27950S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27797,4,0) ∨ k = (768,27797,5,0) ∨ k = (768,27797,6,0) ∨ k = (768,27809,1,0) ∨ k = (768,27809,2,0) ∨ k = (768,27811,1,0) ∨ k = (768,27811,2,0) ∨ k = (768,27822,0,0) ∨ k = (768,27822,1,0) ∨ k = (768,27823,0,0) ∨ k = (768,27824,0,0) ∨ k = (768,27824,1,0) ∨ k = (768,27950,0,0) ∨ k = (768,27950,1,0) ∨ k = (768,27950,2,0) ∨ k = (768,27950,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27797S4O0.box = b := Option.some.inj (sourceP768L27797S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27797S4O0 p w inside
  · subst k
    have same : P768L27797S5O0.box = b := Option.some.inj (sourceP768L27797S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27797S5O0 p w inside
  · subst k
    have same : P768L27797S6O0.box = b := Option.some.inj (sourceP768L27797S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27797S6O0 p w inside
  · subst k
    have same : P768L27809S1O0.box = b := Option.some.inj (sourceP768L27809S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27809S1O0 p w inside
  · subst k
    have same : P768L27809S2O0.box = b := Option.some.inj (sourceP768L27809S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27809S2O0 p w inside
  · subst k
    have same : P768L27811S1O0.box = b := Option.some.inj (sourceP768L27811S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27811S1O0 p w inside
  · subst k
    have same : P768L27811S2O0.box = b := Option.some.inj (sourceP768L27811S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27811S2O0 p w inside
  · subst k
    have same : P768L27822S0O0.box = b := Option.some.inj (sourceP768L27822S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27822S0O0 p w inside
  · subst k
    have same : P768L27822S1O0.box = b := Option.some.inj (sourceP768L27822S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27822S1O0 p w inside
  · subst k
    have same : P768L27823S0O0.box = b := Option.some.inj (sourceP768L27823S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27823S0O0 p w inside
  · subst k
    have same : P768L27824S0O0.box = b := Option.some.inj (sourceP768L27824S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27824S0O0 p w inside
  · subst k
    have same : P768L27824S1O0.box = b := Option.some.inj (sourceP768L27824S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27824S1O0 p w inside
  · subst k
    have same : P768L27950S0O0.box = b := Option.some.inj (sourceP768L27950S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27950S0O0 p w inside
  · subst k
    have same : P768L27950S1O0.box = b := Option.some.inj (sourceP768L27950S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27950S1O0 p w inside
  · subst k
    have same : P768L27950S2O0.box = b := Option.some.inj (sourceP768L27950S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27950S2O0 p w inside
  · subst k
    have same : P768L27950S3O0.box = b := Option.some.inj (sourceP768L27950S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0162.rowP768L27950S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0162
