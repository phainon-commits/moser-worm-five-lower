import Cloud.Route.Crop.AppliedLinksPart0609Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0609Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((609,1824,0,0),P609L1824S0O0.box),((609,1824,3,0),P609L1824S3O0.box),((609,1824,5,0),P609L1824S5O0.box),((609,1836,0,0),P609L1836S0O0.box),((609,1839,0,0),P609L1839S0O0.box),((609,1865,0,0),P609L1865S0O0.box),((609,1865,1,0),P609L1865S1O0.box),((609,1874,0,0),P609L1874S0O0.box),((609,1874,1,0),P609L1874S1O0.box),((609,1880,0,0),P609L1880S0O0.box),((609,1880,1,0),P609L1880S1O0.box),((609,1880,2,0),P609L1880S2O0.box),((609,1880,3,0),P609L1880S3O0.box),((609,1894,0,0),P609L1894S0O0.box),((609,1899,0,0),P609L1899S0O0.box),((609,1899,1,0),P609L1899S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP609L1824S0O0 : source (609,1824,0,0) = some P609L1824S0O0.box := by decide +kernel
theorem sourceP609L1824S3O0 : source (609,1824,3,0) = some P609L1824S3O0.box := by decide +kernel
theorem sourceP609L1824S5O0 : source (609,1824,5,0) = some P609L1824S5O0.box := by decide +kernel
theorem sourceP609L1836S0O0 : source (609,1836,0,0) = some P609L1836S0O0.box := by decide +kernel
theorem sourceP609L1839S0O0 : source (609,1839,0,0) = some P609L1839S0O0.box := by decide +kernel
theorem sourceP609L1865S0O0 : source (609,1865,0,0) = some P609L1865S0O0.box := by decide +kernel
theorem sourceP609L1865S1O0 : source (609,1865,1,0) = some P609L1865S1O0.box := by decide +kernel
theorem sourceP609L1874S0O0 : source (609,1874,0,0) = some P609L1874S0O0.box := by decide +kernel
theorem sourceP609L1874S1O0 : source (609,1874,1,0) = some P609L1874S1O0.box := by decide +kernel
theorem sourceP609L1880S0O0 : source (609,1880,0,0) = some P609L1880S0O0.box := by decide +kernel
theorem sourceP609L1880S1O0 : source (609,1880,1,0) = some P609L1880S1O0.box := by decide +kernel
theorem sourceP609L1880S2O0 : source (609,1880,2,0) = some P609L1880S2O0.box := by decide +kernel
theorem sourceP609L1880S3O0 : source (609,1880,3,0) = some P609L1880S3O0.box := by decide +kernel
theorem sourceP609L1894S0O0 : source (609,1894,0,0) = some P609L1894S0O0.box := by decide +kernel
theorem sourceP609L1899S0O0 : source (609,1899,0,0) = some P609L1899S0O0.box := by decide +kernel
theorem sourceP609L1899S1O0 : source (609,1899,1,0) = some P609L1899S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (609,1824,0,0) ∨ k = (609,1824,3,0) ∨ k = (609,1824,5,0) ∨ k = (609,1836,0,0) ∨ k = (609,1839,0,0) ∨ k = (609,1865,0,0) ∨ k = (609,1865,1,0) ∨ k = (609,1874,0,0) ∨ k = (609,1874,1,0) ∨ k = (609,1880,0,0) ∨ k = (609,1880,1,0) ∨ k = (609,1880,2,0) ∨ k = (609,1880,3,0) ∨ k = (609,1894,0,0) ∨ k = (609,1899,0,0) ∨ k = (609,1899,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0609.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P609L1824S0O0.box = b := Option.some.inj (sourceP609L1824S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1824S0O0 p w inside
  · subst k
    have same : P609L1824S3O0.box = b := Option.some.inj (sourceP609L1824S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1824S3O0 p w inside
  · subst k
    have same : P609L1824S5O0.box = b := Option.some.inj (sourceP609L1824S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1824S5O0 p w inside
  · subst k
    have same : P609L1836S0O0.box = b := Option.some.inj (sourceP609L1836S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1836S0O0 p w inside
  · subst k
    have same : P609L1839S0O0.box = b := Option.some.inj (sourceP609L1839S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1839S0O0 p w inside
  · subst k
    have same : P609L1865S0O0.box = b := Option.some.inj (sourceP609L1865S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1865S0O0 p w inside
  · subst k
    have same : P609L1865S1O0.box = b := Option.some.inj (sourceP609L1865S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1865S1O0 p w inside
  · subst k
    have same : P609L1874S0O0.box = b := Option.some.inj (sourceP609L1874S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1874S0O0 p w inside
  · subst k
    have same : P609L1874S1O0.box = b := Option.some.inj (sourceP609L1874S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1874S1O0 p w inside
  · subst k
    have same : P609L1880S0O0.box = b := Option.some.inj (sourceP609L1880S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1880S0O0 p w inside
  · subst k
    have same : P609L1880S1O0.box = b := Option.some.inj (sourceP609L1880S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1880S1O0 p w inside
  · subst k
    have same : P609L1880S2O0.box = b := Option.some.inj (sourceP609L1880S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1880S2O0 p w inside
  · subst k
    have same : P609L1880S3O0.box = b := Option.some.inj (sourceP609L1880S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1880S3O0 p w inside
  · subst k
    have same : P609L1894S0O0.box = b := Option.some.inj (sourceP609L1894S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1894S0O0 p w inside
  · subst k
    have same : P609L1899S0O0.box = b := Option.some.inj (sourceP609L1899S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1899S0O0 p w inside
  · subst k
    have same : P609L1899S1O0.box = b := Option.some.inj (sourceP609L1899S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0003.rowP609L1899S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0609Block0003
