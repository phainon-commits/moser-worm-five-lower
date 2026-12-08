import Cloud.Route.Crop.AppliedLinksPart0784Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,5422,0,0),P784L5422S0O0.box),((784,5422,1,0),P784L5422S1O0.box),((784,5430,0,0),P784L5430S0O0.box),((784,5430,1,0),P784L5430S1O0.box),((784,5430,4,0),P784L5430S4O0.box),((784,5430,5,0),P784L5430S5O0.box),((784,5846,0,0),P784L5846S0O0.box),((784,5846,1,0),P784L5846S1O0.box),((784,5846,2,0),P784L5846S2O0.box),((784,5846,3,0),P784L5846S3O0.box),((784,5846,4,0),P784L5846S4O0.box),((784,5867,0,0),P784L5867S0O0.box),((784,5867,1,0),P784L5867S1O0.box),((784,5867,2,0),P784L5867S2O0.box),((784,7419,0,0),P784L7419S0O0.box),((784,7419,2,0),P784L7419S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L5422S0O0 : source (784,5422,0,0) = some P784L5422S0O0.box := by decide +kernel
theorem sourceP784L5422S1O0 : source (784,5422,1,0) = some P784L5422S1O0.box := by decide +kernel
theorem sourceP784L5430S0O0 : source (784,5430,0,0) = some P784L5430S0O0.box := by decide +kernel
theorem sourceP784L5430S1O0 : source (784,5430,1,0) = some P784L5430S1O0.box := by decide +kernel
theorem sourceP784L5430S4O0 : source (784,5430,4,0) = some P784L5430S4O0.box := by decide +kernel
theorem sourceP784L5430S5O0 : source (784,5430,5,0) = some P784L5430S5O0.box := by decide +kernel
theorem sourceP784L5846S0O0 : source (784,5846,0,0) = some P784L5846S0O0.box := by decide +kernel
theorem sourceP784L5846S1O0 : source (784,5846,1,0) = some P784L5846S1O0.box := by decide +kernel
theorem sourceP784L5846S2O0 : source (784,5846,2,0) = some P784L5846S2O0.box := by decide +kernel
theorem sourceP784L5846S3O0 : source (784,5846,3,0) = some P784L5846S3O0.box := by decide +kernel
theorem sourceP784L5846S4O0 : source (784,5846,4,0) = some P784L5846S4O0.box := by decide +kernel
theorem sourceP784L5867S0O0 : source (784,5867,0,0) = some P784L5867S0O0.box := by decide +kernel
theorem sourceP784L5867S1O0 : source (784,5867,1,0) = some P784L5867S1O0.box := by decide +kernel
theorem sourceP784L5867S2O0 : source (784,5867,2,0) = some P784L5867S2O0.box := by decide +kernel
theorem sourceP784L7419S0O0 : source (784,7419,0,0) = some P784L7419S0O0.box := by decide +kernel
theorem sourceP784L7419S2O0 : source (784,7419,2,0) = some P784L7419S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,5422,0,0) ∨ k = (784,5422,1,0) ∨ k = (784,5430,0,0) ∨ k = (784,5430,1,0) ∨ k = (784,5430,4,0) ∨ k = (784,5430,5,0) ∨ k = (784,5846,0,0) ∨ k = (784,5846,1,0) ∨ k = (784,5846,2,0) ∨ k = (784,5846,3,0) ∨ k = (784,5846,4,0) ∨ k = (784,5867,0,0) ∨ k = (784,5867,1,0) ∨ k = (784,5867,2,0) ∨ k = (784,7419,0,0) ∨ k = (784,7419,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L5422S0O0.box = b := Option.some.inj (sourceP784L5422S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5422S0O0 p w inside
  · subst k
    have same : P784L5422S1O0.box = b := Option.some.inj (sourceP784L5422S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5422S1O0 p w inside
  · subst k
    have same : P784L5430S0O0.box = b := Option.some.inj (sourceP784L5430S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5430S0O0 p w inside
  · subst k
    have same : P784L5430S1O0.box = b := Option.some.inj (sourceP784L5430S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5430S1O0 p w inside
  · subst k
    have same : P784L5430S4O0.box = b := Option.some.inj (sourceP784L5430S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5430S4O0 p w inside
  · subst k
    have same : P784L5430S5O0.box = b := Option.some.inj (sourceP784L5430S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5430S5O0 p w inside
  · subst k
    have same : P784L5846S0O0.box = b := Option.some.inj (sourceP784L5846S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5846S0O0 p w inside
  · subst k
    have same : P784L5846S1O0.box = b := Option.some.inj (sourceP784L5846S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5846S1O0 p w inside
  · subst k
    have same : P784L5846S2O0.box = b := Option.some.inj (sourceP784L5846S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5846S2O0 p w inside
  · subst k
    have same : P784L5846S3O0.box = b := Option.some.inj (sourceP784L5846S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5846S3O0 p w inside
  · subst k
    have same : P784L5846S4O0.box = b := Option.some.inj (sourceP784L5846S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5846S4O0 p w inside
  · subst k
    have same : P784L5867S0O0.box = b := Option.some.inj (sourceP784L5867S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5867S0O0 p w inside
  · subst k
    have same : P784L5867S1O0.box = b := Option.some.inj (sourceP784L5867S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5867S1O0 p w inside
  · subst k
    have same : P784L5867S2O0.box = b := Option.some.inj (sourceP784L5867S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L5867S2O0 p w inside
  · subst k
    have same : P784L7419S0O0.box = b := Option.some.inj (sourceP784L7419S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L7419S0O0 p w inside
  · subst k
    have same : P784L7419S2O0.box = b := Option.some.inj (sourceP784L7419S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0010.rowP784L7419S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0010
