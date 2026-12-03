import Cloud.Route.Crop.AppliedLinksPart0131Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((131,2193,1,0),P131L2193S1O0.box),((131,2195,0,0),P131L2195S0O0.box),((131,2195,1,0),P131L2195S1O0.box),((131,2199,0,0),P131L2199S0O0.box),((131,2214,0,0),P131L2214S0O0.box),((131,2214,1,0),P131L2214S1O0.box),((131,2214,2,0),P131L2214S2O0.box),((131,2214,3,0),P131L2214S3O0.box),((131,2214,4,0),P131L2214S4O0.box),((131,2220,0,0),P131L2220S0O0.box),((131,2220,1,0),P131L2220S1O0.box),((131,2220,2,0),P131L2220S2O0.box),((131,2220,3,0),P131L2220S3O0.box),((131,2220,5,0),P131L2220S5O0.box),((131,2220,6,0),P131L2220S6O0.box),((131,2220,9,0),P131L2220S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP131L2193S1O0 : source (131,2193,1,0) = some P131L2193S1O0.box := by decide +kernel
theorem sourceP131L2195S0O0 : source (131,2195,0,0) = some P131L2195S0O0.box := by decide +kernel
theorem sourceP131L2195S1O0 : source (131,2195,1,0) = some P131L2195S1O0.box := by decide +kernel
theorem sourceP131L2199S0O0 : source (131,2199,0,0) = some P131L2199S0O0.box := by decide +kernel
theorem sourceP131L2214S0O0 : source (131,2214,0,0) = some P131L2214S0O0.box := by decide +kernel
theorem sourceP131L2214S1O0 : source (131,2214,1,0) = some P131L2214S1O0.box := by decide +kernel
theorem sourceP131L2214S2O0 : source (131,2214,2,0) = some P131L2214S2O0.box := by decide +kernel
theorem sourceP131L2214S3O0 : source (131,2214,3,0) = some P131L2214S3O0.box := by decide +kernel
theorem sourceP131L2214S4O0 : source (131,2214,4,0) = some P131L2214S4O0.box := by decide +kernel
theorem sourceP131L2220S0O0 : source (131,2220,0,0) = some P131L2220S0O0.box := by decide +kernel
theorem sourceP131L2220S1O0 : source (131,2220,1,0) = some P131L2220S1O0.box := by decide +kernel
theorem sourceP131L2220S2O0 : source (131,2220,2,0) = some P131L2220S2O0.box := by decide +kernel
theorem sourceP131L2220S3O0 : source (131,2220,3,0) = some P131L2220S3O0.box := by decide +kernel
theorem sourceP131L2220S5O0 : source (131,2220,5,0) = some P131L2220S5O0.box := by decide +kernel
theorem sourceP131L2220S6O0 : source (131,2220,6,0) = some P131L2220S6O0.box := by decide +kernel
theorem sourceP131L2220S9O0 : source (131,2220,9,0) = some P131L2220S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (131,2193,1,0) ∨ k = (131,2195,0,0) ∨ k = (131,2195,1,0) ∨ k = (131,2199,0,0) ∨ k = (131,2214,0,0) ∨ k = (131,2214,1,0) ∨ k = (131,2214,2,0) ∨ k = (131,2214,3,0) ∨ k = (131,2214,4,0) ∨ k = (131,2220,0,0) ∨ k = (131,2220,1,0) ∨ k = (131,2220,2,0) ∨ k = (131,2220,3,0) ∨ k = (131,2220,5,0) ∨ k = (131,2220,6,0) ∨ k = (131,2220,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0131.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P131L2193S1O0.box = b := Option.some.inj (sourceP131L2193S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2193S1O0 p w inside
  · subst k
    have same : P131L2195S0O0.box = b := Option.some.inj (sourceP131L2195S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2195S0O0 p w inside
  · subst k
    have same : P131L2195S1O0.box = b := Option.some.inj (sourceP131L2195S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2195S1O0 p w inside
  · subst k
    have same : P131L2199S0O0.box = b := Option.some.inj (sourceP131L2199S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2199S0O0 p w inside
  · subst k
    have same : P131L2214S0O0.box = b := Option.some.inj (sourceP131L2214S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2214S0O0 p w inside
  · subst k
    have same : P131L2214S1O0.box = b := Option.some.inj (sourceP131L2214S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2214S1O0 p w inside
  · subst k
    have same : P131L2214S2O0.box = b := Option.some.inj (sourceP131L2214S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2214S2O0 p w inside
  · subst k
    have same : P131L2214S3O0.box = b := Option.some.inj (sourceP131L2214S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2214S3O0 p w inside
  · subst k
    have same : P131L2214S4O0.box = b := Option.some.inj (sourceP131L2214S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2214S4O0 p w inside
  · subst k
    have same : P131L2220S0O0.box = b := Option.some.inj (sourceP131L2220S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2220S0O0 p w inside
  · subst k
    have same : P131L2220S1O0.box = b := Option.some.inj (sourceP131L2220S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2220S1O0 p w inside
  · subst k
    have same : P131L2220S2O0.box = b := Option.some.inj (sourceP131L2220S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2220S2O0 p w inside
  · subst k
    have same : P131L2220S3O0.box = b := Option.some.inj (sourceP131L2220S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2220S3O0 p w inside
  · subst k
    have same : P131L2220S5O0.box = b := Option.some.inj (sourceP131L2220S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2220S5O0 p w inside
  · subst k
    have same : P131L2220S6O0.box = b := Option.some.inj (sourceP131L2220S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2220S6O0 p w inside
  · subst k
    have same : P131L2220S9O0.box = b := Option.some.inj (sourceP131L2220S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0005.rowP131L2220S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0005
