import Cloud.Route.Crop.AppliedLinksPart0768Block0201
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0201
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29614,1,0),P768L29614S1O0.box),((768,29616,5,0),P768L29616S5O0.box),((768,29618,4,0),P768L29618S4O0.box),((768,29627,0,0),P768L29627S0O0.box),((768,29652,3,0),P768L29652S3O0.box),((768,29667,3,0),P768L29667S3O0.box),((768,29683,0,0),P768L29683S0O0.box),((768,29683,4,0),P768L29683S4O0.box),((768,29708,16,0),P768L29708S16O0.box),((768,29708,17,0),P768L29708S17O0.box),((768,29710,0,0),P768L29710S0O0.box),((768,29710,3,0),P768L29710S3O0.box),((768,29725,1,0),P768L29725S1O0.box),((768,29725,5,0),P768L29725S5O0.box),((768,29731,2,0),P768L29731S2O0.box),((768,29743,7,0),P768L29743S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29614S1O0 : source (768,29614,1,0) = some P768L29614S1O0.box := by decide +kernel
theorem sourceP768L29616S5O0 : source (768,29616,5,0) = some P768L29616S5O0.box := by decide +kernel
theorem sourceP768L29618S4O0 : source (768,29618,4,0) = some P768L29618S4O0.box := by decide +kernel
theorem sourceP768L29627S0O0 : source (768,29627,0,0) = some P768L29627S0O0.box := by decide +kernel
theorem sourceP768L29652S3O0 : source (768,29652,3,0) = some P768L29652S3O0.box := by decide +kernel
theorem sourceP768L29667S3O0 : source (768,29667,3,0) = some P768L29667S3O0.box := by decide +kernel
theorem sourceP768L29683S0O0 : source (768,29683,0,0) = some P768L29683S0O0.box := by decide +kernel
theorem sourceP768L29683S4O0 : source (768,29683,4,0) = some P768L29683S4O0.box := by decide +kernel
theorem sourceP768L29708S16O0 : source (768,29708,16,0) = some P768L29708S16O0.box := by decide +kernel
theorem sourceP768L29708S17O0 : source (768,29708,17,0) = some P768L29708S17O0.box := by decide +kernel
theorem sourceP768L29710S0O0 : source (768,29710,0,0) = some P768L29710S0O0.box := by decide +kernel
theorem sourceP768L29710S3O0 : source (768,29710,3,0) = some P768L29710S3O0.box := by decide +kernel
theorem sourceP768L29725S1O0 : source (768,29725,1,0) = some P768L29725S1O0.box := by decide +kernel
theorem sourceP768L29725S5O0 : source (768,29725,5,0) = some P768L29725S5O0.box := by decide +kernel
theorem sourceP768L29731S2O0 : source (768,29731,2,0) = some P768L29731S2O0.box := by decide +kernel
theorem sourceP768L29743S7O0 : source (768,29743,7,0) = some P768L29743S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29614,1,0) ∨ k = (768,29616,5,0) ∨ k = (768,29618,4,0) ∨ k = (768,29627,0,0) ∨ k = (768,29652,3,0) ∨ k = (768,29667,3,0) ∨ k = (768,29683,0,0) ∨ k = (768,29683,4,0) ∨ k = (768,29708,16,0) ∨ k = (768,29708,17,0) ∨ k = (768,29710,0,0) ∨ k = (768,29710,3,0) ∨ k = (768,29725,1,0) ∨ k = (768,29725,5,0) ∨ k = (768,29731,2,0) ∨ k = (768,29743,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29614S1O0.box = b := Option.some.inj (sourceP768L29614S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29614S1O0 p w inside
  · subst k
    have same : P768L29616S5O0.box = b := Option.some.inj (sourceP768L29616S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29616S5O0 p w inside
  · subst k
    have same : P768L29618S4O0.box = b := Option.some.inj (sourceP768L29618S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29618S4O0 p w inside
  · subst k
    have same : P768L29627S0O0.box = b := Option.some.inj (sourceP768L29627S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29627S0O0 p w inside
  · subst k
    have same : P768L29652S3O0.box = b := Option.some.inj (sourceP768L29652S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29652S3O0 p w inside
  · subst k
    have same : P768L29667S3O0.box = b := Option.some.inj (sourceP768L29667S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29667S3O0 p w inside
  · subst k
    have same : P768L29683S0O0.box = b := Option.some.inj (sourceP768L29683S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29683S0O0 p w inside
  · subst k
    have same : P768L29683S4O0.box = b := Option.some.inj (sourceP768L29683S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29683S4O0 p w inside
  · subst k
    have same : P768L29708S16O0.box = b := Option.some.inj (sourceP768L29708S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29708S16O0 p w inside
  · subst k
    have same : P768L29708S17O0.box = b := Option.some.inj (sourceP768L29708S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29708S17O0 p w inside
  · subst k
    have same : P768L29710S0O0.box = b := Option.some.inj (sourceP768L29710S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29710S0O0 p w inside
  · subst k
    have same : P768L29710S3O0.box = b := Option.some.inj (sourceP768L29710S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29710S3O0 p w inside
  · subst k
    have same : P768L29725S1O0.box = b := Option.some.inj (sourceP768L29725S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29725S1O0 p w inside
  · subst k
    have same : P768L29725S5O0.box = b := Option.some.inj (sourceP768L29725S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29725S5O0 p w inside
  · subst k
    have same : P768L29731S2O0.box = b := Option.some.inj (sourceP768L29731S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29731S2O0 p w inside
  · subst k
    have same : P768L29743S7O0.box = b := Option.some.inj (sourceP768L29743S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0201.rowP768L29743S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0201
