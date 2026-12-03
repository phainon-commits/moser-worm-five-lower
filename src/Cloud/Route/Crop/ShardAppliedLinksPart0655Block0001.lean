import Cloud.Route.Crop.AppliedLinksPart0655Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0655Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((655,2245,0,0),P655L2245S0O0.box),((655,2245,3,0),P655L2245S3O0.box),((655,2687,0,0),P655L2687S0O0.box),((655,2687,1,0),P655L2687S1O0.box),((655,2687,2,0),P655L2687S2O0.box),((655,3141,0,0),P655L3141S0O0.box),((655,3141,1,0),P655L3141S1O0.box),((655,3141,2,0),P655L3141S2O0.box),((655,3141,3,0),P655L3141S3O0.box),((655,3141,4,0),P655L3141S4O0.box),((655,3141,8,0),P655L3141S8O0.box),((655,3141,9,0),P655L3141S9O0.box),((655,3141,11,0),P655L3141S11O0.box),((655,3141,12,0),P655L3141S12O0.box),((655,3141,13,0),P655L3141S13O0.box),((655,3187,0,0),P655L3187S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP655L2245S0O0 : source (655,2245,0,0) = some P655L2245S0O0.box := by decide +kernel
theorem sourceP655L2245S3O0 : source (655,2245,3,0) = some P655L2245S3O0.box := by decide +kernel
theorem sourceP655L2687S0O0 : source (655,2687,0,0) = some P655L2687S0O0.box := by decide +kernel
theorem sourceP655L2687S1O0 : source (655,2687,1,0) = some P655L2687S1O0.box := by decide +kernel
theorem sourceP655L2687S2O0 : source (655,2687,2,0) = some P655L2687S2O0.box := by decide +kernel
theorem sourceP655L3141S0O0 : source (655,3141,0,0) = some P655L3141S0O0.box := by decide +kernel
theorem sourceP655L3141S1O0 : source (655,3141,1,0) = some P655L3141S1O0.box := by decide +kernel
theorem sourceP655L3141S2O0 : source (655,3141,2,0) = some P655L3141S2O0.box := by decide +kernel
theorem sourceP655L3141S3O0 : source (655,3141,3,0) = some P655L3141S3O0.box := by decide +kernel
theorem sourceP655L3141S4O0 : source (655,3141,4,0) = some P655L3141S4O0.box := by decide +kernel
theorem sourceP655L3141S8O0 : source (655,3141,8,0) = some P655L3141S8O0.box := by decide +kernel
theorem sourceP655L3141S9O0 : source (655,3141,9,0) = some P655L3141S9O0.box := by decide +kernel
theorem sourceP655L3141S11O0 : source (655,3141,11,0) = some P655L3141S11O0.box := by decide +kernel
theorem sourceP655L3141S12O0 : source (655,3141,12,0) = some P655L3141S12O0.box := by decide +kernel
theorem sourceP655L3141S13O0 : source (655,3141,13,0) = some P655L3141S13O0.box := by decide +kernel
theorem sourceP655L3187S0O0 : source (655,3187,0,0) = some P655L3187S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (655,2245,0,0) ∨ k = (655,2245,3,0) ∨ k = (655,2687,0,0) ∨ k = (655,2687,1,0) ∨ k = (655,2687,2,0) ∨ k = (655,3141,0,0) ∨ k = (655,3141,1,0) ∨ k = (655,3141,2,0) ∨ k = (655,3141,3,0) ∨ k = (655,3141,4,0) ∨ k = (655,3141,8,0) ∨ k = (655,3141,9,0) ∨ k = (655,3141,11,0) ∨ k = (655,3141,12,0) ∨ k = (655,3141,13,0) ∨ k = (655,3187,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0655.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P655L2245S0O0.box = b := Option.some.inj (sourceP655L2245S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L2245S0O0 p w inside
  · subst k
    have same : P655L2245S3O0.box = b := Option.some.inj (sourceP655L2245S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L2245S3O0 p w inside
  · subst k
    have same : P655L2687S0O0.box = b := Option.some.inj (sourceP655L2687S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L2687S0O0 p w inside
  · subst k
    have same : P655L2687S1O0.box = b := Option.some.inj (sourceP655L2687S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L2687S1O0 p w inside
  · subst k
    have same : P655L2687S2O0.box = b := Option.some.inj (sourceP655L2687S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L2687S2O0 p w inside
  · subst k
    have same : P655L3141S0O0.box = b := Option.some.inj (sourceP655L3141S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3141S0O0 p w inside
  · subst k
    have same : P655L3141S1O0.box = b := Option.some.inj (sourceP655L3141S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3141S1O0 p w inside
  · subst k
    have same : P655L3141S2O0.box = b := Option.some.inj (sourceP655L3141S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3141S2O0 p w inside
  · subst k
    have same : P655L3141S3O0.box = b := Option.some.inj (sourceP655L3141S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3141S3O0 p w inside
  · subst k
    have same : P655L3141S4O0.box = b := Option.some.inj (sourceP655L3141S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3141S4O0 p w inside
  · subst k
    have same : P655L3141S8O0.box = b := Option.some.inj (sourceP655L3141S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3141S8O0 p w inside
  · subst k
    have same : P655L3141S9O0.box = b := Option.some.inj (sourceP655L3141S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3141S9O0 p w inside
  · subst k
    have same : P655L3141S11O0.box = b := Option.some.inj (sourceP655L3141S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3141S11O0 p w inside
  · subst k
    have same : P655L3141S12O0.box = b := Option.some.inj (sourceP655L3141S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3141S12O0 p w inside
  · subst k
    have same : P655L3141S13O0.box = b := Option.some.inj (sourceP655L3141S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3141S13O0 p w inside
  · subst k
    have same : P655L3187S0O0.box = b := Option.some.inj (sourceP655L3187S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0001.rowP655L3187S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0655Block0001
