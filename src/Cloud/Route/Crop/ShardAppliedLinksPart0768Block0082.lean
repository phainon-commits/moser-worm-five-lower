import Cloud.Route.Crop.AppliedLinksPart0768Block0082
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0082
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27034,1,0),P768L27034S1O0.box),((768,27034,3,0),P768L27034S3O0.box),((768,27034,5,0),P768L27034S5O0.box),((768,27034,7,0),P768L27034S7O0.box),((768,27034,8,0),P768L27034S8O0.box),((768,27034,9,0),P768L27034S9O0.box),((768,27034,13,0),P768L27034S13O0.box),((768,27034,16,0),P768L27034S16O0.box),((768,27035,0,0),P768L27035S0O0.box),((768,27035,1,0),P768L27035S1O0.box),((768,27035,6,0),P768L27035S6O0.box),((768,27035,7,0),P768L27035S7O0.box),((768,27042,8,0),P768L27042S8O0.box),((768,27042,10,0),P768L27042S10O0.box),((768,27048,1,0),P768L27048S1O0.box),((768,27048,13,0),P768L27048S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27034S1O0 : source (768,27034,1,0) = some P768L27034S1O0.box := by decide +kernel
theorem sourceP768L27034S3O0 : source (768,27034,3,0) = some P768L27034S3O0.box := by decide +kernel
theorem sourceP768L27034S5O0 : source (768,27034,5,0) = some P768L27034S5O0.box := by decide +kernel
theorem sourceP768L27034S7O0 : source (768,27034,7,0) = some P768L27034S7O0.box := by decide +kernel
theorem sourceP768L27034S8O0 : source (768,27034,8,0) = some P768L27034S8O0.box := by decide +kernel
theorem sourceP768L27034S9O0 : source (768,27034,9,0) = some P768L27034S9O0.box := by decide +kernel
theorem sourceP768L27034S13O0 : source (768,27034,13,0) = some P768L27034S13O0.box := by decide +kernel
theorem sourceP768L27034S16O0 : source (768,27034,16,0) = some P768L27034S16O0.box := by decide +kernel
theorem sourceP768L27035S0O0 : source (768,27035,0,0) = some P768L27035S0O0.box := by decide +kernel
theorem sourceP768L27035S1O0 : source (768,27035,1,0) = some P768L27035S1O0.box := by decide +kernel
theorem sourceP768L27035S6O0 : source (768,27035,6,0) = some P768L27035S6O0.box := by decide +kernel
theorem sourceP768L27035S7O0 : source (768,27035,7,0) = some P768L27035S7O0.box := by decide +kernel
theorem sourceP768L27042S8O0 : source (768,27042,8,0) = some P768L27042S8O0.box := by decide +kernel
theorem sourceP768L27042S10O0 : source (768,27042,10,0) = some P768L27042S10O0.box := by decide +kernel
theorem sourceP768L27048S1O0 : source (768,27048,1,0) = some P768L27048S1O0.box := by decide +kernel
theorem sourceP768L27048S13O0 : source (768,27048,13,0) = some P768L27048S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27034,1,0) ∨ k = (768,27034,3,0) ∨ k = (768,27034,5,0) ∨ k = (768,27034,7,0) ∨ k = (768,27034,8,0) ∨ k = (768,27034,9,0) ∨ k = (768,27034,13,0) ∨ k = (768,27034,16,0) ∨ k = (768,27035,0,0) ∨ k = (768,27035,1,0) ∨ k = (768,27035,6,0) ∨ k = (768,27035,7,0) ∨ k = (768,27042,8,0) ∨ k = (768,27042,10,0) ∨ k = (768,27048,1,0) ∨ k = (768,27048,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27034S1O0.box = b := Option.some.inj (sourceP768L27034S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27034S1O0 p w inside
  · subst k
    have same : P768L27034S3O0.box = b := Option.some.inj (sourceP768L27034S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27034S3O0 p w inside
  · subst k
    have same : P768L27034S5O0.box = b := Option.some.inj (sourceP768L27034S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27034S5O0 p w inside
  · subst k
    have same : P768L27034S7O0.box = b := Option.some.inj (sourceP768L27034S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27034S7O0 p w inside
  · subst k
    have same : P768L27034S8O0.box = b := Option.some.inj (sourceP768L27034S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27034S8O0 p w inside
  · subst k
    have same : P768L27034S9O0.box = b := Option.some.inj (sourceP768L27034S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27034S9O0 p w inside
  · subst k
    have same : P768L27034S13O0.box = b := Option.some.inj (sourceP768L27034S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27034S13O0 p w inside
  · subst k
    have same : P768L27034S16O0.box = b := Option.some.inj (sourceP768L27034S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27034S16O0 p w inside
  · subst k
    have same : P768L27035S0O0.box = b := Option.some.inj (sourceP768L27035S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27035S0O0 p w inside
  · subst k
    have same : P768L27035S1O0.box = b := Option.some.inj (sourceP768L27035S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27035S1O0 p w inside
  · subst k
    have same : P768L27035S6O0.box = b := Option.some.inj (sourceP768L27035S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27035S6O0 p w inside
  · subst k
    have same : P768L27035S7O0.box = b := Option.some.inj (sourceP768L27035S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27035S7O0 p w inside
  · subst k
    have same : P768L27042S8O0.box = b := Option.some.inj (sourceP768L27042S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27042S8O0 p w inside
  · subst k
    have same : P768L27042S10O0.box = b := Option.some.inj (sourceP768L27042S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27042S10O0 p w inside
  · subst k
    have same : P768L27048S1O0.box = b := Option.some.inj (sourceP768L27048S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27048S1O0 p w inside
  · subst k
    have same : P768L27048S13O0.box = b := Option.some.inj (sourceP768L27048S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0082.rowP768L27048S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0082
