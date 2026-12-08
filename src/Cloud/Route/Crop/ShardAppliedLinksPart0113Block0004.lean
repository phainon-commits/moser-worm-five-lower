import Cloud.Route.Crop.AppliedLinksPart0113Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,230,0,0),P113L230S0O0.box),((113,250,0,0),P113L250S0O0.box),((113,250,3,0),P113L250S3O0.box),((113,250,10,0),P113L250S10O0.box),((113,250,12,0),P113L250S12O0.box),((113,250,13,0),P113L250S13O0.box),((113,268,0,0),P113L268S0O0.box),((113,268,1,0),P113L268S1O0.box),((113,280,0,0),P113L280S0O0.box),((113,280,1,0),P113L280S1O0.box),((113,280,2,0),P113L280S2O0.box),((113,280,3,0),P113L280S3O0.box),((113,292,1,0),P113L292S1O0.box),((113,292,2,0),P113L292S2O0.box),((113,314,4,0),P113L314S4O0.box),((113,314,7,0),P113L314S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L230S0O0 : source (113,230,0,0) = some P113L230S0O0.box := by decide +kernel
theorem sourceP113L250S0O0 : source (113,250,0,0) = some P113L250S0O0.box := by decide +kernel
theorem sourceP113L250S3O0 : source (113,250,3,0) = some P113L250S3O0.box := by decide +kernel
theorem sourceP113L250S10O0 : source (113,250,10,0) = some P113L250S10O0.box := by decide +kernel
theorem sourceP113L250S12O0 : source (113,250,12,0) = some P113L250S12O0.box := by decide +kernel
theorem sourceP113L250S13O0 : source (113,250,13,0) = some P113L250S13O0.box := by decide +kernel
theorem sourceP113L268S0O0 : source (113,268,0,0) = some P113L268S0O0.box := by decide +kernel
theorem sourceP113L268S1O0 : source (113,268,1,0) = some P113L268S1O0.box := by decide +kernel
theorem sourceP113L280S0O0 : source (113,280,0,0) = some P113L280S0O0.box := by decide +kernel
theorem sourceP113L280S1O0 : source (113,280,1,0) = some P113L280S1O0.box := by decide +kernel
theorem sourceP113L280S2O0 : source (113,280,2,0) = some P113L280S2O0.box := by decide +kernel
theorem sourceP113L280S3O0 : source (113,280,3,0) = some P113L280S3O0.box := by decide +kernel
theorem sourceP113L292S1O0 : source (113,292,1,0) = some P113L292S1O0.box := by decide +kernel
theorem sourceP113L292S2O0 : source (113,292,2,0) = some P113L292S2O0.box := by decide +kernel
theorem sourceP113L314S4O0 : source (113,314,4,0) = some P113L314S4O0.box := by decide +kernel
theorem sourceP113L314S7O0 : source (113,314,7,0) = some P113L314S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,230,0,0) ∨ k = (113,250,0,0) ∨ k = (113,250,3,0) ∨ k = (113,250,10,0) ∨ k = (113,250,12,0) ∨ k = (113,250,13,0) ∨ k = (113,268,0,0) ∨ k = (113,268,1,0) ∨ k = (113,280,0,0) ∨ k = (113,280,1,0) ∨ k = (113,280,2,0) ∨ k = (113,280,3,0) ∨ k = (113,292,1,0) ∨ k = (113,292,2,0) ∨ k = (113,314,4,0) ∨ k = (113,314,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L230S0O0.box = b := Option.some.inj (sourceP113L230S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L230S0O0 p w inside
  · subst k
    have same : P113L250S0O0.box = b := Option.some.inj (sourceP113L250S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L250S0O0 p w inside
  · subst k
    have same : P113L250S3O0.box = b := Option.some.inj (sourceP113L250S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L250S3O0 p w inside
  · subst k
    have same : P113L250S10O0.box = b := Option.some.inj (sourceP113L250S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L250S10O0 p w inside
  · subst k
    have same : P113L250S12O0.box = b := Option.some.inj (sourceP113L250S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L250S12O0 p w inside
  · subst k
    have same : P113L250S13O0.box = b := Option.some.inj (sourceP113L250S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L250S13O0 p w inside
  · subst k
    have same : P113L268S0O0.box = b := Option.some.inj (sourceP113L268S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L268S0O0 p w inside
  · subst k
    have same : P113L268S1O0.box = b := Option.some.inj (sourceP113L268S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L268S1O0 p w inside
  · subst k
    have same : P113L280S0O0.box = b := Option.some.inj (sourceP113L280S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L280S0O0 p w inside
  · subst k
    have same : P113L280S1O0.box = b := Option.some.inj (sourceP113L280S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L280S1O0 p w inside
  · subst k
    have same : P113L280S2O0.box = b := Option.some.inj (sourceP113L280S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L280S2O0 p w inside
  · subst k
    have same : P113L280S3O0.box = b := Option.some.inj (sourceP113L280S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L280S3O0 p w inside
  · subst k
    have same : P113L292S1O0.box = b := Option.some.inj (sourceP113L292S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L292S1O0 p w inside
  · subst k
    have same : P113L292S2O0.box = b := Option.some.inj (sourceP113L292S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L292S2O0 p w inside
  · subst k
    have same : P113L314S4O0.box = b := Option.some.inj (sourceP113L314S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L314S4O0 p w inside
  · subst k
    have same : P113L314S7O0.box = b := Option.some.inj (sourceP113L314S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0004.rowP113L314S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0004
