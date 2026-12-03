import Cloud.Route.Crop.AppliedLinksPart0768Block0209
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0209
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29910,17,0),P768L29910S17O0.box),((768,29914,1,0),P768L29914S1O0.box),((768,29916,2,0),P768L29916S2O0.box),((768,29916,8,0),P768L29916S8O0.box),((768,29919,0,0),P768L29919S0O0.box),((768,29932,8,0),P768L29932S8O0.box),((768,29939,0,0),P768L29939S0O0.box),((768,29939,1,0),P768L29939S1O0.box),((768,29940,2,0),P768L29940S2O0.box),((768,29942,6,0),P768L29942S6O0.box),((768,29945,1,0),P768L29945S1O0.box),((768,29953,1,0),P768L29953S1O0.box),((768,29953,10,0),P768L29953S10O0.box),((768,29953,11,0),P768L29953S11O0.box),((768,29960,10,0),P768L29960S10O0.box),((768,29965,1,0),P768L29965S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29910S17O0 : source (768,29910,17,0) = some P768L29910S17O0.box := by decide +kernel
theorem sourceP768L29914S1O0 : source (768,29914,1,0) = some P768L29914S1O0.box := by decide +kernel
theorem sourceP768L29916S2O0 : source (768,29916,2,0) = some P768L29916S2O0.box := by decide +kernel
theorem sourceP768L29916S8O0 : source (768,29916,8,0) = some P768L29916S8O0.box := by decide +kernel
theorem sourceP768L29919S0O0 : source (768,29919,0,0) = some P768L29919S0O0.box := by decide +kernel
theorem sourceP768L29932S8O0 : source (768,29932,8,0) = some P768L29932S8O0.box := by decide +kernel
theorem sourceP768L29939S0O0 : source (768,29939,0,0) = some P768L29939S0O0.box := by decide +kernel
theorem sourceP768L29939S1O0 : source (768,29939,1,0) = some P768L29939S1O0.box := by decide +kernel
theorem sourceP768L29940S2O0 : source (768,29940,2,0) = some P768L29940S2O0.box := by decide +kernel
theorem sourceP768L29942S6O0 : source (768,29942,6,0) = some P768L29942S6O0.box := by decide +kernel
theorem sourceP768L29945S1O0 : source (768,29945,1,0) = some P768L29945S1O0.box := by decide +kernel
theorem sourceP768L29953S1O0 : source (768,29953,1,0) = some P768L29953S1O0.box := by decide +kernel
theorem sourceP768L29953S10O0 : source (768,29953,10,0) = some P768L29953S10O0.box := by decide +kernel
theorem sourceP768L29953S11O0 : source (768,29953,11,0) = some P768L29953S11O0.box := by decide +kernel
theorem sourceP768L29960S10O0 : source (768,29960,10,0) = some P768L29960S10O0.box := by decide +kernel
theorem sourceP768L29965S1O0 : source (768,29965,1,0) = some P768L29965S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29910,17,0) ∨ k = (768,29914,1,0) ∨ k = (768,29916,2,0) ∨ k = (768,29916,8,0) ∨ k = (768,29919,0,0) ∨ k = (768,29932,8,0) ∨ k = (768,29939,0,0) ∨ k = (768,29939,1,0) ∨ k = (768,29940,2,0) ∨ k = (768,29942,6,0) ∨ k = (768,29945,1,0) ∨ k = (768,29953,1,0) ∨ k = (768,29953,10,0) ∨ k = (768,29953,11,0) ∨ k = (768,29960,10,0) ∨ k = (768,29965,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29910S17O0.box = b := Option.some.inj (sourceP768L29910S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29910S17O0 p w inside
  · subst k
    have same : P768L29914S1O0.box = b := Option.some.inj (sourceP768L29914S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29914S1O0 p w inside
  · subst k
    have same : P768L29916S2O0.box = b := Option.some.inj (sourceP768L29916S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29916S2O0 p w inside
  · subst k
    have same : P768L29916S8O0.box = b := Option.some.inj (sourceP768L29916S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29916S8O0 p w inside
  · subst k
    have same : P768L29919S0O0.box = b := Option.some.inj (sourceP768L29919S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29919S0O0 p w inside
  · subst k
    have same : P768L29932S8O0.box = b := Option.some.inj (sourceP768L29932S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29932S8O0 p w inside
  · subst k
    have same : P768L29939S0O0.box = b := Option.some.inj (sourceP768L29939S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29939S0O0 p w inside
  · subst k
    have same : P768L29939S1O0.box = b := Option.some.inj (sourceP768L29939S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29939S1O0 p w inside
  · subst k
    have same : P768L29940S2O0.box = b := Option.some.inj (sourceP768L29940S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29940S2O0 p w inside
  · subst k
    have same : P768L29942S6O0.box = b := Option.some.inj (sourceP768L29942S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29942S6O0 p w inside
  · subst k
    have same : P768L29945S1O0.box = b := Option.some.inj (sourceP768L29945S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29945S1O0 p w inside
  · subst k
    have same : P768L29953S1O0.box = b := Option.some.inj (sourceP768L29953S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29953S1O0 p w inside
  · subst k
    have same : P768L29953S10O0.box = b := Option.some.inj (sourceP768L29953S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29953S10O0 p w inside
  · subst k
    have same : P768L29953S11O0.box = b := Option.some.inj (sourceP768L29953S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29953S11O0 p w inside
  · subst k
    have same : P768L29960S10O0.box = b := Option.some.inj (sourceP768L29960S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29960S10O0 p w inside
  · subst k
    have same : P768L29965S1O0.box = b := Option.some.inj (sourceP768L29965S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0209.rowP768L29965S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0209
