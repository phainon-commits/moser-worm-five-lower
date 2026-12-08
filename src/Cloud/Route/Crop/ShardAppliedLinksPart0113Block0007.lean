import Cloud.Route.Crop.AppliedLinksPart0113Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,498,5,0),P113L498S5O0.box),((113,565,0,0),P113L565S0O0.box),((113,610,0,0),P113L610S0O0.box),((113,640,0,0),P113L640S0O0.box),((113,640,5,0),P113L640S5O0.box),((113,641,0,0),P113L641S0O0.box),((113,641,4,0),P113L641S4O0.box),((113,644,1,0),P113L644S1O0.box),((113,644,3,0),P113L644S3O0.box),((113,644,4,0),P113L644S4O0.box),((113,659,0,0),P113L659S0O0.box),((113,674,0,0),P113L674S0O0.box),((113,674,1,0),P113L674S1O0.box),((113,674,2,0),P113L674S2O0.box),((113,772,16,0),P113L772S16O0.box),((113,780,2,0),P113L780S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L498S5O0 : source (113,498,5,0) = some P113L498S5O0.box := by decide +kernel
theorem sourceP113L565S0O0 : source (113,565,0,0) = some P113L565S0O0.box := by decide +kernel
theorem sourceP113L610S0O0 : source (113,610,0,0) = some P113L610S0O0.box := by decide +kernel
theorem sourceP113L640S0O0 : source (113,640,0,0) = some P113L640S0O0.box := by decide +kernel
theorem sourceP113L640S5O0 : source (113,640,5,0) = some P113L640S5O0.box := by decide +kernel
theorem sourceP113L641S0O0 : source (113,641,0,0) = some P113L641S0O0.box := by decide +kernel
theorem sourceP113L641S4O0 : source (113,641,4,0) = some P113L641S4O0.box := by decide +kernel
theorem sourceP113L644S1O0 : source (113,644,1,0) = some P113L644S1O0.box := by decide +kernel
theorem sourceP113L644S3O0 : source (113,644,3,0) = some P113L644S3O0.box := by decide +kernel
theorem sourceP113L644S4O0 : source (113,644,4,0) = some P113L644S4O0.box := by decide +kernel
theorem sourceP113L659S0O0 : source (113,659,0,0) = some P113L659S0O0.box := by decide +kernel
theorem sourceP113L674S0O0 : source (113,674,0,0) = some P113L674S0O0.box := by decide +kernel
theorem sourceP113L674S1O0 : source (113,674,1,0) = some P113L674S1O0.box := by decide +kernel
theorem sourceP113L674S2O0 : source (113,674,2,0) = some P113L674S2O0.box := by decide +kernel
theorem sourceP113L772S16O0 : source (113,772,16,0) = some P113L772S16O0.box := by decide +kernel
theorem sourceP113L780S2O0 : source (113,780,2,0) = some P113L780S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,498,5,0) ∨ k = (113,565,0,0) ∨ k = (113,610,0,0) ∨ k = (113,640,0,0) ∨ k = (113,640,5,0) ∨ k = (113,641,0,0) ∨ k = (113,641,4,0) ∨ k = (113,644,1,0) ∨ k = (113,644,3,0) ∨ k = (113,644,4,0) ∨ k = (113,659,0,0) ∨ k = (113,674,0,0) ∨ k = (113,674,1,0) ∨ k = (113,674,2,0) ∨ k = (113,772,16,0) ∨ k = (113,780,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L498S5O0.box = b := Option.some.inj (sourceP113L498S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L498S5O0 p w inside
  · subst k
    have same : P113L565S0O0.box = b := Option.some.inj (sourceP113L565S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L565S0O0 p w inside
  · subst k
    have same : P113L610S0O0.box = b := Option.some.inj (sourceP113L610S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L610S0O0 p w inside
  · subst k
    have same : P113L640S0O0.box = b := Option.some.inj (sourceP113L640S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L640S0O0 p w inside
  · subst k
    have same : P113L640S5O0.box = b := Option.some.inj (sourceP113L640S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L640S5O0 p w inside
  · subst k
    have same : P113L641S0O0.box = b := Option.some.inj (sourceP113L641S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L641S0O0 p w inside
  · subst k
    have same : P113L641S4O0.box = b := Option.some.inj (sourceP113L641S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L641S4O0 p w inside
  · subst k
    have same : P113L644S1O0.box = b := Option.some.inj (sourceP113L644S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L644S1O0 p w inside
  · subst k
    have same : P113L644S3O0.box = b := Option.some.inj (sourceP113L644S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L644S3O0 p w inside
  · subst k
    have same : P113L644S4O0.box = b := Option.some.inj (sourceP113L644S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L644S4O0 p w inside
  · subst k
    have same : P113L659S0O0.box = b := Option.some.inj (sourceP113L659S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L659S0O0 p w inside
  · subst k
    have same : P113L674S0O0.box = b := Option.some.inj (sourceP113L674S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L674S0O0 p w inside
  · subst k
    have same : P113L674S1O0.box = b := Option.some.inj (sourceP113L674S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L674S1O0 p w inside
  · subst k
    have same : P113L674S2O0.box = b := Option.some.inj (sourceP113L674S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L674S2O0 p w inside
  · subst k
    have same : P113L772S16O0.box = b := Option.some.inj (sourceP113L772S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L772S16O0 p w inside
  · subst k
    have same : P113L780S2O0.box = b := Option.some.inj (sourceP113L780S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0007.rowP113L780S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0007
