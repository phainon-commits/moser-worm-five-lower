import Cloud.Route.Crop.AppliedLinksPart0784Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,1812,5,0),P784L1812S5O0.box),((784,1812,6,0),P784L1812S6O0.box),((784,1812,7,0),P784L1812S7O0.box),((784,1853,0,0),P784L1853S0O0.box),((784,1853,1,0),P784L1853S1O0.box),((784,1853,2,0),P784L1853S2O0.box),((784,1853,3,0),P784L1853S3O0.box),((784,1864,0,0),P784L1864S0O0.box),((784,1864,1,0),P784L1864S1O0.box),((784,1864,3,0),P784L1864S3O0.box),((784,1872,7,0),P784L1872S7O0.box),((784,1872,9,0),P784L1872S9O0.box),((784,1899,0,0),P784L1899S0O0.box),((784,1940,3,0),P784L1940S3O0.box),((784,1944,0,0),P784L1944S0O0.box),((784,1944,1,0),P784L1944S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L1812S5O0 : source (784,1812,5,0) = some P784L1812S5O0.box := by decide +kernel
theorem sourceP784L1812S6O0 : source (784,1812,6,0) = some P784L1812S6O0.box := by decide +kernel
theorem sourceP784L1812S7O0 : source (784,1812,7,0) = some P784L1812S7O0.box := by decide +kernel
theorem sourceP784L1853S0O0 : source (784,1853,0,0) = some P784L1853S0O0.box := by decide +kernel
theorem sourceP784L1853S1O0 : source (784,1853,1,0) = some P784L1853S1O0.box := by decide +kernel
theorem sourceP784L1853S2O0 : source (784,1853,2,0) = some P784L1853S2O0.box := by decide +kernel
theorem sourceP784L1853S3O0 : source (784,1853,3,0) = some P784L1853S3O0.box := by decide +kernel
theorem sourceP784L1864S0O0 : source (784,1864,0,0) = some P784L1864S0O0.box := by decide +kernel
theorem sourceP784L1864S1O0 : source (784,1864,1,0) = some P784L1864S1O0.box := by decide +kernel
theorem sourceP784L1864S3O0 : source (784,1864,3,0) = some P784L1864S3O0.box := by decide +kernel
theorem sourceP784L1872S7O0 : source (784,1872,7,0) = some P784L1872S7O0.box := by decide +kernel
theorem sourceP784L1872S9O0 : source (784,1872,9,0) = some P784L1872S9O0.box := by decide +kernel
theorem sourceP784L1899S0O0 : source (784,1899,0,0) = some P784L1899S0O0.box := by decide +kernel
theorem sourceP784L1940S3O0 : source (784,1940,3,0) = some P784L1940S3O0.box := by decide +kernel
theorem sourceP784L1944S0O0 : source (784,1944,0,0) = some P784L1944S0O0.box := by decide +kernel
theorem sourceP784L1944S1O0 : source (784,1944,1,0) = some P784L1944S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,1812,5,0) ∨ k = (784,1812,6,0) ∨ k = (784,1812,7,0) ∨ k = (784,1853,0,0) ∨ k = (784,1853,1,0) ∨ k = (784,1853,2,0) ∨ k = (784,1853,3,0) ∨ k = (784,1864,0,0) ∨ k = (784,1864,1,0) ∨ k = (784,1864,3,0) ∨ k = (784,1872,7,0) ∨ k = (784,1872,9,0) ∨ k = (784,1899,0,0) ∨ k = (784,1940,3,0) ∨ k = (784,1944,0,0) ∨ k = (784,1944,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L1812S5O0.box = b := Option.some.inj (sourceP784L1812S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1812S5O0 p w inside
  · subst k
    have same : P784L1812S6O0.box = b := Option.some.inj (sourceP784L1812S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1812S6O0 p w inside
  · subst k
    have same : P784L1812S7O0.box = b := Option.some.inj (sourceP784L1812S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1812S7O0 p w inside
  · subst k
    have same : P784L1853S0O0.box = b := Option.some.inj (sourceP784L1853S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1853S0O0 p w inside
  · subst k
    have same : P784L1853S1O0.box = b := Option.some.inj (sourceP784L1853S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1853S1O0 p w inside
  · subst k
    have same : P784L1853S2O0.box = b := Option.some.inj (sourceP784L1853S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1853S2O0 p w inside
  · subst k
    have same : P784L1853S3O0.box = b := Option.some.inj (sourceP784L1853S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1853S3O0 p w inside
  · subst k
    have same : P784L1864S0O0.box = b := Option.some.inj (sourceP784L1864S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1864S0O0 p w inside
  · subst k
    have same : P784L1864S1O0.box = b := Option.some.inj (sourceP784L1864S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1864S1O0 p w inside
  · subst k
    have same : P784L1864S3O0.box = b := Option.some.inj (sourceP784L1864S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1864S3O0 p w inside
  · subst k
    have same : P784L1872S7O0.box = b := Option.some.inj (sourceP784L1872S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1872S7O0 p w inside
  · subst k
    have same : P784L1872S9O0.box = b := Option.some.inj (sourceP784L1872S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1872S9O0 p w inside
  · subst k
    have same : P784L1899S0O0.box = b := Option.some.inj (sourceP784L1899S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1899S0O0 p w inside
  · subst k
    have same : P784L1940S3O0.box = b := Option.some.inj (sourceP784L1940S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1940S3O0 p w inside
  · subst k
    have same : P784L1944S0O0.box = b := Option.some.inj (sourceP784L1944S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1944S0O0 p w inside
  · subst k
    have same : P784L1944S1O0.box = b := Option.some.inj (sourceP784L1944S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0006.rowP784L1944S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0006
