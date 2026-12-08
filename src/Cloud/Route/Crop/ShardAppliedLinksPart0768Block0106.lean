import Cloud.Route.Crop.AppliedLinksPart0768Block0106
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0106
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27499,3,0),P768L27499S3O0.box),((768,27499,4,0),P768L27499S4O0.box),((768,27499,5,0),P768L27499S5O0.box),((768,27499,7,0),P768L27499S7O0.box),((768,27499,8,0),P768L27499S8O0.box),((768,27499,9,0),P768L27499S9O0.box),((768,27499,10,0),P768L27499S10O0.box),((768,27499,11,0),P768L27499S11O0.box),((768,27500,1,0),P768L27500S1O0.box),((768,27500,2,0),P768L27500S2O0.box),((768,27500,3,0),P768L27500S3O0.box),((768,27500,4,0),P768L27500S4O0.box),((768,27501,0,0),P768L27501S0O0.box),((768,27501,1,0),P768L27501S1O0.box),((768,27501,2,0),P768L27501S2O0.box),((768,27501,3,0),P768L27501S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27499S3O0 : source (768,27499,3,0) = some P768L27499S3O0.box := by decide +kernel
theorem sourceP768L27499S4O0 : source (768,27499,4,0) = some P768L27499S4O0.box := by decide +kernel
theorem sourceP768L27499S5O0 : source (768,27499,5,0) = some P768L27499S5O0.box := by decide +kernel
theorem sourceP768L27499S7O0 : source (768,27499,7,0) = some P768L27499S7O0.box := by decide +kernel
theorem sourceP768L27499S8O0 : source (768,27499,8,0) = some P768L27499S8O0.box := by decide +kernel
theorem sourceP768L27499S9O0 : source (768,27499,9,0) = some P768L27499S9O0.box := by decide +kernel
theorem sourceP768L27499S10O0 : source (768,27499,10,0) = some P768L27499S10O0.box := by decide +kernel
theorem sourceP768L27499S11O0 : source (768,27499,11,0) = some P768L27499S11O0.box := by decide +kernel
theorem sourceP768L27500S1O0 : source (768,27500,1,0) = some P768L27500S1O0.box := by decide +kernel
theorem sourceP768L27500S2O0 : source (768,27500,2,0) = some P768L27500S2O0.box := by decide +kernel
theorem sourceP768L27500S3O0 : source (768,27500,3,0) = some P768L27500S3O0.box := by decide +kernel
theorem sourceP768L27500S4O0 : source (768,27500,4,0) = some P768L27500S4O0.box := by decide +kernel
theorem sourceP768L27501S0O0 : source (768,27501,0,0) = some P768L27501S0O0.box := by decide +kernel
theorem sourceP768L27501S1O0 : source (768,27501,1,0) = some P768L27501S1O0.box := by decide +kernel
theorem sourceP768L27501S2O0 : source (768,27501,2,0) = some P768L27501S2O0.box := by decide +kernel
theorem sourceP768L27501S3O0 : source (768,27501,3,0) = some P768L27501S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27499,3,0) ∨ k = (768,27499,4,0) ∨ k = (768,27499,5,0) ∨ k = (768,27499,7,0) ∨ k = (768,27499,8,0) ∨ k = (768,27499,9,0) ∨ k = (768,27499,10,0) ∨ k = (768,27499,11,0) ∨ k = (768,27500,1,0) ∨ k = (768,27500,2,0) ∨ k = (768,27500,3,0) ∨ k = (768,27500,4,0) ∨ k = (768,27501,0,0) ∨ k = (768,27501,1,0) ∨ k = (768,27501,2,0) ∨ k = (768,27501,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27499S3O0.box = b := Option.some.inj (sourceP768L27499S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27499S3O0 p w inside
  · subst k
    have same : P768L27499S4O0.box = b := Option.some.inj (sourceP768L27499S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27499S4O0 p w inside
  · subst k
    have same : P768L27499S5O0.box = b := Option.some.inj (sourceP768L27499S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27499S5O0 p w inside
  · subst k
    have same : P768L27499S7O0.box = b := Option.some.inj (sourceP768L27499S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27499S7O0 p w inside
  · subst k
    have same : P768L27499S8O0.box = b := Option.some.inj (sourceP768L27499S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27499S8O0 p w inside
  · subst k
    have same : P768L27499S9O0.box = b := Option.some.inj (sourceP768L27499S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27499S9O0 p w inside
  · subst k
    have same : P768L27499S10O0.box = b := Option.some.inj (sourceP768L27499S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27499S10O0 p w inside
  · subst k
    have same : P768L27499S11O0.box = b := Option.some.inj (sourceP768L27499S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27499S11O0 p w inside
  · subst k
    have same : P768L27500S1O0.box = b := Option.some.inj (sourceP768L27500S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27500S1O0 p w inside
  · subst k
    have same : P768L27500S2O0.box = b := Option.some.inj (sourceP768L27500S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27500S2O0 p w inside
  · subst k
    have same : P768L27500S3O0.box = b := Option.some.inj (sourceP768L27500S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27500S3O0 p w inside
  · subst k
    have same : P768L27500S4O0.box = b := Option.some.inj (sourceP768L27500S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27500S4O0 p w inside
  · subst k
    have same : P768L27501S0O0.box = b := Option.some.inj (sourceP768L27501S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27501S0O0 p w inside
  · subst k
    have same : P768L27501S1O0.box = b := Option.some.inj (sourceP768L27501S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27501S1O0 p w inside
  · subst k
    have same : P768L27501S2O0.box = b := Option.some.inj (sourceP768L27501S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27501S2O0 p w inside
  · subst k
    have same : P768L27501S3O0.box = b := Option.some.inj (sourceP768L27501S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0106.rowP768L27501S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0106
