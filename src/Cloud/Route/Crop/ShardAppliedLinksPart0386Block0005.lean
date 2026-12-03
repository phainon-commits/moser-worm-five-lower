import Cloud.Route.Crop.AppliedLinksPart0386Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0386Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((386,1393,10,0),P386L1393S10O0.box),((386,1603,0,0),P386L1603S0O0.box),((386,1951,0,0),P386L1951S0O0.box),((386,1951,1,0),P386L1951S1O0.box),((386,1951,2,0),P386L1951S2O0.box),((386,1951,3,0),P386L1951S3O0.box),((386,1951,4,0),P386L1951S4O0.box),((386,1951,5,0),P386L1951S5O0.box),((386,1964,0,0),P386L1964S0O0.box),((386,1964,1,0),P386L1964S1O0.box),((386,1964,2,0),P386L1964S2O0.box),((386,1964,3,0),P386L1964S3O0.box),((386,1964,4,0),P386L1964S4O0.box),((386,1964,5,0),P386L1964S5O0.box),((386,1978,0,0),P386L1978S0O0.box),((386,1978,1,0),P386L1978S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP386L1393S10O0 : source (386,1393,10,0) = some P386L1393S10O0.box := by decide +kernel
theorem sourceP386L1603S0O0 : source (386,1603,0,0) = some P386L1603S0O0.box := by decide +kernel
theorem sourceP386L1951S0O0 : source (386,1951,0,0) = some P386L1951S0O0.box := by decide +kernel
theorem sourceP386L1951S1O0 : source (386,1951,1,0) = some P386L1951S1O0.box := by decide +kernel
theorem sourceP386L1951S2O0 : source (386,1951,2,0) = some P386L1951S2O0.box := by decide +kernel
theorem sourceP386L1951S3O0 : source (386,1951,3,0) = some P386L1951S3O0.box := by decide +kernel
theorem sourceP386L1951S4O0 : source (386,1951,4,0) = some P386L1951S4O0.box := by decide +kernel
theorem sourceP386L1951S5O0 : source (386,1951,5,0) = some P386L1951S5O0.box := by decide +kernel
theorem sourceP386L1964S0O0 : source (386,1964,0,0) = some P386L1964S0O0.box := by decide +kernel
theorem sourceP386L1964S1O0 : source (386,1964,1,0) = some P386L1964S1O0.box := by decide +kernel
theorem sourceP386L1964S2O0 : source (386,1964,2,0) = some P386L1964S2O0.box := by decide +kernel
theorem sourceP386L1964S3O0 : source (386,1964,3,0) = some P386L1964S3O0.box := by decide +kernel
theorem sourceP386L1964S4O0 : source (386,1964,4,0) = some P386L1964S4O0.box := by decide +kernel
theorem sourceP386L1964S5O0 : source (386,1964,5,0) = some P386L1964S5O0.box := by decide +kernel
theorem sourceP386L1978S0O0 : source (386,1978,0,0) = some P386L1978S0O0.box := by decide +kernel
theorem sourceP386L1978S1O0 : source (386,1978,1,0) = some P386L1978S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (386,1393,10,0) ∨ k = (386,1603,0,0) ∨ k = (386,1951,0,0) ∨ k = (386,1951,1,0) ∨ k = (386,1951,2,0) ∨ k = (386,1951,3,0) ∨ k = (386,1951,4,0) ∨ k = (386,1951,5,0) ∨ k = (386,1964,0,0) ∨ k = (386,1964,1,0) ∨ k = (386,1964,2,0) ∨ k = (386,1964,3,0) ∨ k = (386,1964,4,0) ∨ k = (386,1964,5,0) ∨ k = (386,1978,0,0) ∨ k = (386,1978,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0386.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P386L1393S10O0.box = b := Option.some.inj (sourceP386L1393S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1393S10O0 p w inside
  · subst k
    have same : P386L1603S0O0.box = b := Option.some.inj (sourceP386L1603S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1603S0O0 p w inside
  · subst k
    have same : P386L1951S0O0.box = b := Option.some.inj (sourceP386L1951S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1951S0O0 p w inside
  · subst k
    have same : P386L1951S1O0.box = b := Option.some.inj (sourceP386L1951S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1951S1O0 p w inside
  · subst k
    have same : P386L1951S2O0.box = b := Option.some.inj (sourceP386L1951S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1951S2O0 p w inside
  · subst k
    have same : P386L1951S3O0.box = b := Option.some.inj (sourceP386L1951S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1951S3O0 p w inside
  · subst k
    have same : P386L1951S4O0.box = b := Option.some.inj (sourceP386L1951S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1951S4O0 p w inside
  · subst k
    have same : P386L1951S5O0.box = b := Option.some.inj (sourceP386L1951S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1951S5O0 p w inside
  · subst k
    have same : P386L1964S0O0.box = b := Option.some.inj (sourceP386L1964S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1964S0O0 p w inside
  · subst k
    have same : P386L1964S1O0.box = b := Option.some.inj (sourceP386L1964S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1964S1O0 p w inside
  · subst k
    have same : P386L1964S2O0.box = b := Option.some.inj (sourceP386L1964S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1964S2O0 p w inside
  · subst k
    have same : P386L1964S3O0.box = b := Option.some.inj (sourceP386L1964S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1964S3O0 p w inside
  · subst k
    have same : P386L1964S4O0.box = b := Option.some.inj (sourceP386L1964S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1964S4O0 p w inside
  · subst k
    have same : P386L1964S5O0.box = b := Option.some.inj (sourceP386L1964S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1964S5O0 p w inside
  · subst k
    have same : P386L1978S0O0.box = b := Option.some.inj (sourceP386L1978S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1978S0O0 p w inside
  · subst k
    have same : P386L1978S1O0.box = b := Option.some.inj (sourceP386L1978S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0005.rowP386L1978S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0386Block0005
