import Cloud.Route.Crop.AppliedLinksPart0131Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((131,2811,8,0),P131L2811S8O0.box),((131,2811,9,0),P131L2811S9O0.box),((131,2811,10,0),P131L2811S10O0.box),((131,2811,11,0),P131L2811S11O0.box),((131,3267,0,0),P131L3267S0O0.box),((131,3267,1,0),P131L3267S1O0.box),((131,3267,2,0),P131L3267S2O0.box),((131,3331,1,0),P131L3331S1O0.box),((131,3331,2,0),P131L3331S2O0.box),((131,3331,3,0),P131L3331S3O0.box),((131,3340,0,0),P131L3340S0O0.box),((131,3340,1,0),P131L3340S1O0.box),((131,3340,2,0),P131L3340S2O0.box),((131,3340,3,0),P131L3340S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP131L2811S8O0 : source (131,2811,8,0) = some P131L2811S8O0.box := by decide +kernel
theorem sourceP131L2811S9O0 : source (131,2811,9,0) = some P131L2811S9O0.box := by decide +kernel
theorem sourceP131L2811S10O0 : source (131,2811,10,0) = some P131L2811S10O0.box := by decide +kernel
theorem sourceP131L2811S11O0 : source (131,2811,11,0) = some P131L2811S11O0.box := by decide +kernel
theorem sourceP131L3267S0O0 : source (131,3267,0,0) = some P131L3267S0O0.box := by decide +kernel
theorem sourceP131L3267S1O0 : source (131,3267,1,0) = some P131L3267S1O0.box := by decide +kernel
theorem sourceP131L3267S2O0 : source (131,3267,2,0) = some P131L3267S2O0.box := by decide +kernel
theorem sourceP131L3331S1O0 : source (131,3331,1,0) = some P131L3331S1O0.box := by decide +kernel
theorem sourceP131L3331S2O0 : source (131,3331,2,0) = some P131L3331S2O0.box := by decide +kernel
theorem sourceP131L3331S3O0 : source (131,3331,3,0) = some P131L3331S3O0.box := by decide +kernel
theorem sourceP131L3340S0O0 : source (131,3340,0,0) = some P131L3340S0O0.box := by decide +kernel
theorem sourceP131L3340S1O0 : source (131,3340,1,0) = some P131L3340S1O0.box := by decide +kernel
theorem sourceP131L3340S2O0 : source (131,3340,2,0) = some P131L3340S2O0.box := by decide +kernel
theorem sourceP131L3340S3O0 : source (131,3340,3,0) = some P131L3340S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (131,2811,8,0) ∨ k = (131,2811,9,0) ∨ k = (131,2811,10,0) ∨ k = (131,2811,11,0) ∨ k = (131,3267,0,0) ∨ k = (131,3267,1,0) ∨ k = (131,3267,2,0) ∨ k = (131,3331,1,0) ∨ k = (131,3331,2,0) ∨ k = (131,3331,3,0) ∨ k = (131,3340,0,0) ∨ k = (131,3340,1,0) ∨ k = (131,3340,2,0) ∨ k = (131,3340,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0131.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · subst k
    have same : P131L2811S8O0.box = b := Option.some.inj (sourceP131L2811S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L2811S8O0 p w inside
  · subst k
    have same : P131L2811S9O0.box = b := Option.some.inj (sourceP131L2811S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L2811S9O0 p w inside
  · subst k
    have same : P131L2811S10O0.box = b := Option.some.inj (sourceP131L2811S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L2811S10O0 p w inside
  · subst k
    have same : P131L2811S11O0.box = b := Option.some.inj (sourceP131L2811S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L2811S11O0 p w inside
  · subst k
    have same : P131L3267S0O0.box = b := Option.some.inj (sourceP131L3267S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L3267S0O0 p w inside
  · subst k
    have same : P131L3267S1O0.box = b := Option.some.inj (sourceP131L3267S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L3267S1O0 p w inside
  · subst k
    have same : P131L3267S2O0.box = b := Option.some.inj (sourceP131L3267S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L3267S2O0 p w inside
  · subst k
    have same : P131L3331S1O0.box = b := Option.some.inj (sourceP131L3331S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L3331S1O0 p w inside
  · subst k
    have same : P131L3331S2O0.box = b := Option.some.inj (sourceP131L3331S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L3331S2O0 p w inside
  · subst k
    have same : P131L3331S3O0.box = b := Option.some.inj (sourceP131L3331S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L3331S3O0 p w inside
  · subst k
    have same : P131L3340S0O0.box = b := Option.some.inj (sourceP131L3340S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L3340S0O0 p w inside
  · subst k
    have same : P131L3340S1O0.box = b := Option.some.inj (sourceP131L3340S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L3340S1O0 p w inside
  · subst k
    have same : P131L3340S2O0.box = b := Option.some.inj (sourceP131L3340S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L3340S2O0 p w inside
  · subst k
    have same : P131L3340S3O0.box = b := Option.some.inj (sourceP131L3340S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0011.rowP131L3340S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0011
