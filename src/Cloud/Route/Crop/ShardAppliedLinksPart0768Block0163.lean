import Cloud.Route.Crop.AppliedLinksPart0768Block0163
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0163
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28001,0,0),P768L28001S0O0.box),((768,28037,0,0),P768L28037S0O0.box),((768,28037,2,0),P768L28037S2O0.box),((768,28037,3,0),P768L28037S3O0.box),((768,28049,11,0),P768L28049S11O0.box),((768,28049,13,0),P768L28049S13O0.box),((768,28157,0,0),P768L28157S0O0.box),((768,28231,1,0),P768L28231S1O0.box),((768,28245,13,0),P768L28245S13O0.box),((768,28245,15,0),P768L28245S15O0.box),((768,28245,18,0),P768L28245S18O0.box),((768,28245,24,0),P768L28245S24O0.box),((768,28245,25,0),P768L28245S25O0.box),((768,28251,4,0),P768L28251S4O0.box),((768,28253,9,0),P768L28253S9O0.box),((768,28254,3,0),P768L28254S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28001S0O0 : source (768,28001,0,0) = some P768L28001S0O0.box := by decide +kernel
theorem sourceP768L28037S0O0 : source (768,28037,0,0) = some P768L28037S0O0.box := by decide +kernel
theorem sourceP768L28037S2O0 : source (768,28037,2,0) = some P768L28037S2O0.box := by decide +kernel
theorem sourceP768L28037S3O0 : source (768,28037,3,0) = some P768L28037S3O0.box := by decide +kernel
theorem sourceP768L28049S11O0 : source (768,28049,11,0) = some P768L28049S11O0.box := by decide +kernel
theorem sourceP768L28049S13O0 : source (768,28049,13,0) = some P768L28049S13O0.box := by decide +kernel
theorem sourceP768L28157S0O0 : source (768,28157,0,0) = some P768L28157S0O0.box := by decide +kernel
theorem sourceP768L28231S1O0 : source (768,28231,1,0) = some P768L28231S1O0.box := by decide +kernel
theorem sourceP768L28245S13O0 : source (768,28245,13,0) = some P768L28245S13O0.box := by decide +kernel
theorem sourceP768L28245S15O0 : source (768,28245,15,0) = some P768L28245S15O0.box := by decide +kernel
theorem sourceP768L28245S18O0 : source (768,28245,18,0) = some P768L28245S18O0.box := by decide +kernel
theorem sourceP768L28245S24O0 : source (768,28245,24,0) = some P768L28245S24O0.box := by decide +kernel
theorem sourceP768L28245S25O0 : source (768,28245,25,0) = some P768L28245S25O0.box := by decide +kernel
theorem sourceP768L28251S4O0 : source (768,28251,4,0) = some P768L28251S4O0.box := by decide +kernel
theorem sourceP768L28253S9O0 : source (768,28253,9,0) = some P768L28253S9O0.box := by decide +kernel
theorem sourceP768L28254S3O0 : source (768,28254,3,0) = some P768L28254S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28001,0,0) ∨ k = (768,28037,0,0) ∨ k = (768,28037,2,0) ∨ k = (768,28037,3,0) ∨ k = (768,28049,11,0) ∨ k = (768,28049,13,0) ∨ k = (768,28157,0,0) ∨ k = (768,28231,1,0) ∨ k = (768,28245,13,0) ∨ k = (768,28245,15,0) ∨ k = (768,28245,18,0) ∨ k = (768,28245,24,0) ∨ k = (768,28245,25,0) ∨ k = (768,28251,4,0) ∨ k = (768,28253,9,0) ∨ k = (768,28254,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28001S0O0.box = b := Option.some.inj (sourceP768L28001S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28001S0O0 p w inside
  · subst k
    have same : P768L28037S0O0.box = b := Option.some.inj (sourceP768L28037S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28037S0O0 p w inside
  · subst k
    have same : P768L28037S2O0.box = b := Option.some.inj (sourceP768L28037S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28037S2O0 p w inside
  · subst k
    have same : P768L28037S3O0.box = b := Option.some.inj (sourceP768L28037S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28037S3O0 p w inside
  · subst k
    have same : P768L28049S11O0.box = b := Option.some.inj (sourceP768L28049S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28049S11O0 p w inside
  · subst k
    have same : P768L28049S13O0.box = b := Option.some.inj (sourceP768L28049S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28049S13O0 p w inside
  · subst k
    have same : P768L28157S0O0.box = b := Option.some.inj (sourceP768L28157S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28157S0O0 p w inside
  · subst k
    have same : P768L28231S1O0.box = b := Option.some.inj (sourceP768L28231S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28231S1O0 p w inside
  · subst k
    have same : P768L28245S13O0.box = b := Option.some.inj (sourceP768L28245S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28245S13O0 p w inside
  · subst k
    have same : P768L28245S15O0.box = b := Option.some.inj (sourceP768L28245S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28245S15O0 p w inside
  · subst k
    have same : P768L28245S18O0.box = b := Option.some.inj (sourceP768L28245S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28245S18O0 p w inside
  · subst k
    have same : P768L28245S24O0.box = b := Option.some.inj (sourceP768L28245S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28245S24O0 p w inside
  · subst k
    have same : P768L28245S25O0.box = b := Option.some.inj (sourceP768L28245S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28245S25O0 p w inside
  · subst k
    have same : P768L28251S4O0.box = b := Option.some.inj (sourceP768L28251S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28251S4O0 p w inside
  · subst k
    have same : P768L28253S9O0.box = b := Option.some.inj (sourceP768L28253S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28253S9O0 p w inside
  · subst k
    have same : P768L28254S3O0.box = b := Option.some.inj (sourceP768L28254S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0163.rowP768L28254S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0163
