import Cloud.Route.Crop.AppliedLinksPart0380Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((380,2080,4,0),P380L2080S4O0.box),((380,2080,5,0),P380L2080S5O0.box),((380,2080,6,0),P380L2080S6O0.box),((380,2080,7,0),P380L2080S7O0.box),((380,2080,8,0),P380L2080S8O0.box),((380,2080,9,0),P380L2080S9O0.box),((380,2084,0,0),P380L2084S0O0.box),((380,2084,1,0),P380L2084S1O0.box),((380,2084,2,0),P380L2084S2O0.box),((380,2084,3,0),P380L2084S3O0.box),((380,2084,4,0),P380L2084S4O0.box),((380,2084,5,0),P380L2084S5O0.box),((380,2090,0,0),P380L2090S0O0.box),((380,2090,3,0),P380L2090S3O0.box),((380,2096,1,0),P380L2096S1O0.box),((380,2096,2,0),P380L2096S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP380L2080S4O0 : source (380,2080,4,0) = some P380L2080S4O0.box := by decide +kernel
theorem sourceP380L2080S5O0 : source (380,2080,5,0) = some P380L2080S5O0.box := by decide +kernel
theorem sourceP380L2080S6O0 : source (380,2080,6,0) = some P380L2080S6O0.box := by decide +kernel
theorem sourceP380L2080S7O0 : source (380,2080,7,0) = some P380L2080S7O0.box := by decide +kernel
theorem sourceP380L2080S8O0 : source (380,2080,8,0) = some P380L2080S8O0.box := by decide +kernel
theorem sourceP380L2080S9O0 : source (380,2080,9,0) = some P380L2080S9O0.box := by decide +kernel
theorem sourceP380L2084S0O0 : source (380,2084,0,0) = some P380L2084S0O0.box := by decide +kernel
theorem sourceP380L2084S1O0 : source (380,2084,1,0) = some P380L2084S1O0.box := by decide +kernel
theorem sourceP380L2084S2O0 : source (380,2084,2,0) = some P380L2084S2O0.box := by decide +kernel
theorem sourceP380L2084S3O0 : source (380,2084,3,0) = some P380L2084S3O0.box := by decide +kernel
theorem sourceP380L2084S4O0 : source (380,2084,4,0) = some P380L2084S4O0.box := by decide +kernel
theorem sourceP380L2084S5O0 : source (380,2084,5,0) = some P380L2084S5O0.box := by decide +kernel
theorem sourceP380L2090S0O0 : source (380,2090,0,0) = some P380L2090S0O0.box := by decide +kernel
theorem sourceP380L2090S3O0 : source (380,2090,3,0) = some P380L2090S3O0.box := by decide +kernel
theorem sourceP380L2096S1O0 : source (380,2096,1,0) = some P380L2096S1O0.box := by decide +kernel
theorem sourceP380L2096S2O0 : source (380,2096,2,0) = some P380L2096S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (380,2080,4,0) ∨ k = (380,2080,5,0) ∨ k = (380,2080,6,0) ∨ k = (380,2080,7,0) ∨ k = (380,2080,8,0) ∨ k = (380,2080,9,0) ∨ k = (380,2084,0,0) ∨ k = (380,2084,1,0) ∨ k = (380,2084,2,0) ∨ k = (380,2084,3,0) ∨ k = (380,2084,4,0) ∨ k = (380,2084,5,0) ∨ k = (380,2090,0,0) ∨ k = (380,2090,3,0) ∨ k = (380,2096,1,0) ∨ k = (380,2096,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0380.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P380L2080S4O0.box = b := Option.some.inj (sourceP380L2080S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2080S4O0 p w inside
  · subst k
    have same : P380L2080S5O0.box = b := Option.some.inj (sourceP380L2080S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2080S5O0 p w inside
  · subst k
    have same : P380L2080S6O0.box = b := Option.some.inj (sourceP380L2080S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2080S6O0 p w inside
  · subst k
    have same : P380L2080S7O0.box = b := Option.some.inj (sourceP380L2080S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2080S7O0 p w inside
  · subst k
    have same : P380L2080S8O0.box = b := Option.some.inj (sourceP380L2080S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2080S8O0 p w inside
  · subst k
    have same : P380L2080S9O0.box = b := Option.some.inj (sourceP380L2080S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2080S9O0 p w inside
  · subst k
    have same : P380L2084S0O0.box = b := Option.some.inj (sourceP380L2084S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2084S0O0 p w inside
  · subst k
    have same : P380L2084S1O0.box = b := Option.some.inj (sourceP380L2084S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2084S1O0 p w inside
  · subst k
    have same : P380L2084S2O0.box = b := Option.some.inj (sourceP380L2084S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2084S2O0 p w inside
  · subst k
    have same : P380L2084S3O0.box = b := Option.some.inj (sourceP380L2084S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2084S3O0 p w inside
  · subst k
    have same : P380L2084S4O0.box = b := Option.some.inj (sourceP380L2084S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2084S4O0 p w inside
  · subst k
    have same : P380L2084S5O0.box = b := Option.some.inj (sourceP380L2084S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2084S5O0 p w inside
  · subst k
    have same : P380L2090S0O0.box = b := Option.some.inj (sourceP380L2090S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2090S0O0 p w inside
  · subst k
    have same : P380L2090S3O0.box = b := Option.some.inj (sourceP380L2090S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2090S3O0 p w inside
  · subst k
    have same : P380L2096S1O0.box = b := Option.some.inj (sourceP380L2096S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2096S1O0 p w inside
  · subst k
    have same : P380L2096S2O0.box = b := Option.some.inj (sourceP380L2096S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0005.rowP380L2096S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0005
