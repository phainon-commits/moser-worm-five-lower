import Cloud.Route.Crop.AppliedLinksPart0527Block0048
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0048
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,4239,20,0),P527L4239S20O0.box),((527,4246,0,0),P527L4246S0O0.box),((527,4246,1,0),P527L4246S1O0.box),((527,4246,2,0),P527L4246S2O0.box),((527,4246,3,0),P527L4246S3O0.box),((527,4246,4,0),P527L4246S4O0.box),((527,4246,8,0),P527L4246S8O0.box),((527,4246,9,0),P527L4246S9O0.box),((527,4246,16,0),P527L4246S16O0.box),((527,4246,17,0),P527L4246S17O0.box),((527,4246,18,0),P527L4246S18O0.box),((527,4258,0,0),P527L4258S0O0.box),((527,4258,1,0),P527L4258S1O0.box),((527,4280,0,0),P527L4280S0O0.box),((527,4280,1,0),P527L4280S1O0.box),((527,4280,2,0),P527L4280S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L4239S20O0 : source (527,4239,20,0) = some P527L4239S20O0.box := by decide +kernel
theorem sourceP527L4246S0O0 : source (527,4246,0,0) = some P527L4246S0O0.box := by decide +kernel
theorem sourceP527L4246S1O0 : source (527,4246,1,0) = some P527L4246S1O0.box := by decide +kernel
theorem sourceP527L4246S2O0 : source (527,4246,2,0) = some P527L4246S2O0.box := by decide +kernel
theorem sourceP527L4246S3O0 : source (527,4246,3,0) = some P527L4246S3O0.box := by decide +kernel
theorem sourceP527L4246S4O0 : source (527,4246,4,0) = some P527L4246S4O0.box := by decide +kernel
theorem sourceP527L4246S8O0 : source (527,4246,8,0) = some P527L4246S8O0.box := by decide +kernel
theorem sourceP527L4246S9O0 : source (527,4246,9,0) = some P527L4246S9O0.box := by decide +kernel
theorem sourceP527L4246S16O0 : source (527,4246,16,0) = some P527L4246S16O0.box := by decide +kernel
theorem sourceP527L4246S17O0 : source (527,4246,17,0) = some P527L4246S17O0.box := by decide +kernel
theorem sourceP527L4246S18O0 : source (527,4246,18,0) = some P527L4246S18O0.box := by decide +kernel
theorem sourceP527L4258S0O0 : source (527,4258,0,0) = some P527L4258S0O0.box := by decide +kernel
theorem sourceP527L4258S1O0 : source (527,4258,1,0) = some P527L4258S1O0.box := by decide +kernel
theorem sourceP527L4280S0O0 : source (527,4280,0,0) = some P527L4280S0O0.box := by decide +kernel
theorem sourceP527L4280S1O0 : source (527,4280,1,0) = some P527L4280S1O0.box := by decide +kernel
theorem sourceP527L4280S2O0 : source (527,4280,2,0) = some P527L4280S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,4239,20,0) ∨ k = (527,4246,0,0) ∨ k = (527,4246,1,0) ∨ k = (527,4246,2,0) ∨ k = (527,4246,3,0) ∨ k = (527,4246,4,0) ∨ k = (527,4246,8,0) ∨ k = (527,4246,9,0) ∨ k = (527,4246,16,0) ∨ k = (527,4246,17,0) ∨ k = (527,4246,18,0) ∨ k = (527,4258,0,0) ∨ k = (527,4258,1,0) ∨ k = (527,4280,0,0) ∨ k = (527,4280,1,0) ∨ k = (527,4280,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L4239S20O0.box = b := Option.some.inj (sourceP527L4239S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4239S20O0 p w inside
  · subst k
    have same : P527L4246S0O0.box = b := Option.some.inj (sourceP527L4246S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4246S0O0 p w inside
  · subst k
    have same : P527L4246S1O0.box = b := Option.some.inj (sourceP527L4246S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4246S1O0 p w inside
  · subst k
    have same : P527L4246S2O0.box = b := Option.some.inj (sourceP527L4246S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4246S2O0 p w inside
  · subst k
    have same : P527L4246S3O0.box = b := Option.some.inj (sourceP527L4246S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4246S3O0 p w inside
  · subst k
    have same : P527L4246S4O0.box = b := Option.some.inj (sourceP527L4246S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4246S4O0 p w inside
  · subst k
    have same : P527L4246S8O0.box = b := Option.some.inj (sourceP527L4246S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4246S8O0 p w inside
  · subst k
    have same : P527L4246S9O0.box = b := Option.some.inj (sourceP527L4246S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4246S9O0 p w inside
  · subst k
    have same : P527L4246S16O0.box = b := Option.some.inj (sourceP527L4246S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4246S16O0 p w inside
  · subst k
    have same : P527L4246S17O0.box = b := Option.some.inj (sourceP527L4246S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4246S17O0 p w inside
  · subst k
    have same : P527L4246S18O0.box = b := Option.some.inj (sourceP527L4246S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4246S18O0 p w inside
  · subst k
    have same : P527L4258S0O0.box = b := Option.some.inj (sourceP527L4258S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4258S0O0 p w inside
  · subst k
    have same : P527L4258S1O0.box = b := Option.some.inj (sourceP527L4258S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4258S1O0 p w inside
  · subst k
    have same : P527L4280S0O0.box = b := Option.some.inj (sourceP527L4280S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4280S0O0 p w inside
  · subst k
    have same : P527L4280S1O0.box = b := Option.some.inj (sourceP527L4280S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4280S1O0 p w inside
  · subst k
    have same : P527L4280S2O0.box = b := Option.some.inj (sourceP527L4280S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0048.rowP527L4280S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0048
