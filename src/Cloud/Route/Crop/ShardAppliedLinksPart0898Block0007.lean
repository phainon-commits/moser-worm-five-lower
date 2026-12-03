import Cloud.Route.Crop.AppliedLinksPart0898Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,2122,8,0),P898L2122S8O0.box),((898,2122,10,0),P898L2122S10O0.box),((898,2122,13,0),P898L2122S13O0.box),((898,2122,15,0),P898L2122S15O0.box),((898,2122,16,0),P898L2122S16O0.box),((898,2122,17,0),P898L2122S17O0.box),((898,2122,20,0),P898L2122S20O0.box),((898,2122,22,0),P898L2122S22O0.box),((898,2122,23,0),P898L2122S23O0.box),((898,2122,24,0),P898L2122S24O0.box),((898,2122,25,0),P898L2122S25O0.box),((898,2122,27,0),P898L2122S27O0.box),((898,2122,28,0),P898L2122S28O0.box),((898,2122,30,0),P898L2122S30O0.box),((898,2134,0,0),P898L2134S0O0.box),((898,2134,1,0),P898L2134S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L2122S8O0 : source (898,2122,8,0) = some P898L2122S8O0.box := by decide +kernel
theorem sourceP898L2122S10O0 : source (898,2122,10,0) = some P898L2122S10O0.box := by decide +kernel
theorem sourceP898L2122S13O0 : source (898,2122,13,0) = some P898L2122S13O0.box := by decide +kernel
theorem sourceP898L2122S15O0 : source (898,2122,15,0) = some P898L2122S15O0.box := by decide +kernel
theorem sourceP898L2122S16O0 : source (898,2122,16,0) = some P898L2122S16O0.box := by decide +kernel
theorem sourceP898L2122S17O0 : source (898,2122,17,0) = some P898L2122S17O0.box := by decide +kernel
theorem sourceP898L2122S20O0 : source (898,2122,20,0) = some P898L2122S20O0.box := by decide +kernel
theorem sourceP898L2122S22O0 : source (898,2122,22,0) = some P898L2122S22O0.box := by decide +kernel
theorem sourceP898L2122S23O0 : source (898,2122,23,0) = some P898L2122S23O0.box := by decide +kernel
theorem sourceP898L2122S24O0 : source (898,2122,24,0) = some P898L2122S24O0.box := by decide +kernel
theorem sourceP898L2122S25O0 : source (898,2122,25,0) = some P898L2122S25O0.box := by decide +kernel
theorem sourceP898L2122S27O0 : source (898,2122,27,0) = some P898L2122S27O0.box := by decide +kernel
theorem sourceP898L2122S28O0 : source (898,2122,28,0) = some P898L2122S28O0.box := by decide +kernel
theorem sourceP898L2122S30O0 : source (898,2122,30,0) = some P898L2122S30O0.box := by decide +kernel
theorem sourceP898L2134S0O0 : source (898,2134,0,0) = some P898L2134S0O0.box := by decide +kernel
theorem sourceP898L2134S1O0 : source (898,2134,1,0) = some P898L2134S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,2122,8,0) ∨ k = (898,2122,10,0) ∨ k = (898,2122,13,0) ∨ k = (898,2122,15,0) ∨ k = (898,2122,16,0) ∨ k = (898,2122,17,0) ∨ k = (898,2122,20,0) ∨ k = (898,2122,22,0) ∨ k = (898,2122,23,0) ∨ k = (898,2122,24,0) ∨ k = (898,2122,25,0) ∨ k = (898,2122,27,0) ∨ k = (898,2122,28,0) ∨ k = (898,2122,30,0) ∨ k = (898,2134,0,0) ∨ k = (898,2134,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L2122S8O0.box = b := Option.some.inj (sourceP898L2122S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S8O0 p w inside
  · subst k
    have same : P898L2122S10O0.box = b := Option.some.inj (sourceP898L2122S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S10O0 p w inside
  · subst k
    have same : P898L2122S13O0.box = b := Option.some.inj (sourceP898L2122S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S13O0 p w inside
  · subst k
    have same : P898L2122S15O0.box = b := Option.some.inj (sourceP898L2122S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S15O0 p w inside
  · subst k
    have same : P898L2122S16O0.box = b := Option.some.inj (sourceP898L2122S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S16O0 p w inside
  · subst k
    have same : P898L2122S17O0.box = b := Option.some.inj (sourceP898L2122S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S17O0 p w inside
  · subst k
    have same : P898L2122S20O0.box = b := Option.some.inj (sourceP898L2122S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S20O0 p w inside
  · subst k
    have same : P898L2122S22O0.box = b := Option.some.inj (sourceP898L2122S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S22O0 p w inside
  · subst k
    have same : P898L2122S23O0.box = b := Option.some.inj (sourceP898L2122S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S23O0 p w inside
  · subst k
    have same : P898L2122S24O0.box = b := Option.some.inj (sourceP898L2122S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S24O0 p w inside
  · subst k
    have same : P898L2122S25O0.box = b := Option.some.inj (sourceP898L2122S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S25O0 p w inside
  · subst k
    have same : P898L2122S27O0.box = b := Option.some.inj (sourceP898L2122S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S27O0 p w inside
  · subst k
    have same : P898L2122S28O0.box = b := Option.some.inj (sourceP898L2122S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S28O0 p w inside
  · subst k
    have same : P898L2122S30O0.box = b := Option.some.inj (sourceP898L2122S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2122S30O0 p w inside
  · subst k
    have same : P898L2134S0O0.box = b := Option.some.inj (sourceP898L2134S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2134S0O0 p w inside
  · subst k
    have same : P898L2134S1O0.box = b := Option.some.inj (sourceP898L2134S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0007.rowP898L2134S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0007
