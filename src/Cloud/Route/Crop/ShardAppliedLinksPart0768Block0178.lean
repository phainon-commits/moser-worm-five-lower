import Cloud.Route.Crop.AppliedLinksPart0768Block0178
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0178
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28812,11,0),P768L28812S11O0.box),((768,28812,12,0),P768L28812S12O0.box),((768,28812,13,0),P768L28812S13O0.box),((768,28813,0,0),P768L28813S0O0.box),((768,28820,1,0),P768L28820S1O0.box),((768,28820,2,0),P768L28820S2O0.box),((768,28820,3,0),P768L28820S3O0.box),((768,28820,10,0),P768L28820S10O0.box),((768,28820,11,0),P768L28820S11O0.box),((768,28820,15,0),P768L28820S15O0.box),((768,28820,16,0),P768L28820S16O0.box),((768,28826,1,0),P768L28826S1O0.box),((768,28826,2,0),P768L28826S2O0.box),((768,28826,8,0),P768L28826S8O0.box),((768,28826,9,0),P768L28826S9O0.box),((768,28826,10,0),P768L28826S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28812S11O0 : source (768,28812,11,0) = some P768L28812S11O0.box := by decide +kernel
theorem sourceP768L28812S12O0 : source (768,28812,12,0) = some P768L28812S12O0.box := by decide +kernel
theorem sourceP768L28812S13O0 : source (768,28812,13,0) = some P768L28812S13O0.box := by decide +kernel
theorem sourceP768L28813S0O0 : source (768,28813,0,0) = some P768L28813S0O0.box := by decide +kernel
theorem sourceP768L28820S1O0 : source (768,28820,1,0) = some P768L28820S1O0.box := by decide +kernel
theorem sourceP768L28820S2O0 : source (768,28820,2,0) = some P768L28820S2O0.box := by decide +kernel
theorem sourceP768L28820S3O0 : source (768,28820,3,0) = some P768L28820S3O0.box := by decide +kernel
theorem sourceP768L28820S10O0 : source (768,28820,10,0) = some P768L28820S10O0.box := by decide +kernel
theorem sourceP768L28820S11O0 : source (768,28820,11,0) = some P768L28820S11O0.box := by decide +kernel
theorem sourceP768L28820S15O0 : source (768,28820,15,0) = some P768L28820S15O0.box := by decide +kernel
theorem sourceP768L28820S16O0 : source (768,28820,16,0) = some P768L28820S16O0.box := by decide +kernel
theorem sourceP768L28826S1O0 : source (768,28826,1,0) = some P768L28826S1O0.box := by decide +kernel
theorem sourceP768L28826S2O0 : source (768,28826,2,0) = some P768L28826S2O0.box := by decide +kernel
theorem sourceP768L28826S8O0 : source (768,28826,8,0) = some P768L28826S8O0.box := by decide +kernel
theorem sourceP768L28826S9O0 : source (768,28826,9,0) = some P768L28826S9O0.box := by decide +kernel
theorem sourceP768L28826S10O0 : source (768,28826,10,0) = some P768L28826S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28812,11,0) ∨ k = (768,28812,12,0) ∨ k = (768,28812,13,0) ∨ k = (768,28813,0,0) ∨ k = (768,28820,1,0) ∨ k = (768,28820,2,0) ∨ k = (768,28820,3,0) ∨ k = (768,28820,10,0) ∨ k = (768,28820,11,0) ∨ k = (768,28820,15,0) ∨ k = (768,28820,16,0) ∨ k = (768,28826,1,0) ∨ k = (768,28826,2,0) ∨ k = (768,28826,8,0) ∨ k = (768,28826,9,0) ∨ k = (768,28826,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28812S11O0.box = b := Option.some.inj (sourceP768L28812S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28812S11O0 p w inside
  · subst k
    have same : P768L28812S12O0.box = b := Option.some.inj (sourceP768L28812S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28812S12O0 p w inside
  · subst k
    have same : P768L28812S13O0.box = b := Option.some.inj (sourceP768L28812S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28812S13O0 p w inside
  · subst k
    have same : P768L28813S0O0.box = b := Option.some.inj (sourceP768L28813S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28813S0O0 p w inside
  · subst k
    have same : P768L28820S1O0.box = b := Option.some.inj (sourceP768L28820S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28820S1O0 p w inside
  · subst k
    have same : P768L28820S2O0.box = b := Option.some.inj (sourceP768L28820S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28820S2O0 p w inside
  · subst k
    have same : P768L28820S3O0.box = b := Option.some.inj (sourceP768L28820S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28820S3O0 p w inside
  · subst k
    have same : P768L28820S10O0.box = b := Option.some.inj (sourceP768L28820S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28820S10O0 p w inside
  · subst k
    have same : P768L28820S11O0.box = b := Option.some.inj (sourceP768L28820S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28820S11O0 p w inside
  · subst k
    have same : P768L28820S15O0.box = b := Option.some.inj (sourceP768L28820S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28820S15O0 p w inside
  · subst k
    have same : P768L28820S16O0.box = b := Option.some.inj (sourceP768L28820S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28820S16O0 p w inside
  · subst k
    have same : P768L28826S1O0.box = b := Option.some.inj (sourceP768L28826S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28826S1O0 p w inside
  · subst k
    have same : P768L28826S2O0.box = b := Option.some.inj (sourceP768L28826S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28826S2O0 p w inside
  · subst k
    have same : P768L28826S8O0.box = b := Option.some.inj (sourceP768L28826S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28826S8O0 p w inside
  · subst k
    have same : P768L28826S9O0.box = b := Option.some.inj (sourceP768L28826S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28826S9O0 p w inside
  · subst k
    have same : P768L28826S10O0.box = b := Option.some.inj (sourceP768L28826S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0178.rowP768L28826S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0178
