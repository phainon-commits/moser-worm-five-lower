import Cloud.Route.Crop.AppliedLinksPart0380Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((380,149,0,0),P380L149S0O0.box),((380,149,1,0),P380L149S1O0.box),((380,149,2,0),P380L149S2O0.box),((380,149,3,0),P380L149S3O0.box),((380,150,0,0),P380L150S0O0.box),((380,150,1,0),P380L150S1O0.box),((380,150,2,0),P380L150S2O0.box),((380,150,3,0),P380L150S3O0.box),((380,150,4,0),P380L150S4O0.box),((380,155,0,0),P380L155S0O0.box),((380,166,0,0),P380L166S0O0.box),((380,166,1,0),P380L166S1O0.box),((380,173,0,0),P380L173S0O0.box),((380,173,2,0),P380L173S2O0.box),((380,173,3,0),P380L173S3O0.box),((380,173,4,0),P380L173S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP380L149S0O0 : source (380,149,0,0) = some P380L149S0O0.box := by decide +kernel
theorem sourceP380L149S1O0 : source (380,149,1,0) = some P380L149S1O0.box := by decide +kernel
theorem sourceP380L149S2O0 : source (380,149,2,0) = some P380L149S2O0.box := by decide +kernel
theorem sourceP380L149S3O0 : source (380,149,3,0) = some P380L149S3O0.box := by decide +kernel
theorem sourceP380L150S0O0 : source (380,150,0,0) = some P380L150S0O0.box := by decide +kernel
theorem sourceP380L150S1O0 : source (380,150,1,0) = some P380L150S1O0.box := by decide +kernel
theorem sourceP380L150S2O0 : source (380,150,2,0) = some P380L150S2O0.box := by decide +kernel
theorem sourceP380L150S3O0 : source (380,150,3,0) = some P380L150S3O0.box := by decide +kernel
theorem sourceP380L150S4O0 : source (380,150,4,0) = some P380L150S4O0.box := by decide +kernel
theorem sourceP380L155S0O0 : source (380,155,0,0) = some P380L155S0O0.box := by decide +kernel
theorem sourceP380L166S0O0 : source (380,166,0,0) = some P380L166S0O0.box := by decide +kernel
theorem sourceP380L166S1O0 : source (380,166,1,0) = some P380L166S1O0.box := by decide +kernel
theorem sourceP380L173S0O0 : source (380,173,0,0) = some P380L173S0O0.box := by decide +kernel
theorem sourceP380L173S2O0 : source (380,173,2,0) = some P380L173S2O0.box := by decide +kernel
theorem sourceP380L173S3O0 : source (380,173,3,0) = some P380L173S3O0.box := by decide +kernel
theorem sourceP380L173S4O0 : source (380,173,4,0) = some P380L173S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (380,149,0,0) ∨ k = (380,149,1,0) ∨ k = (380,149,2,0) ∨ k = (380,149,3,0) ∨ k = (380,150,0,0) ∨ k = (380,150,1,0) ∨ k = (380,150,2,0) ∨ k = (380,150,3,0) ∨ k = (380,150,4,0) ∨ k = (380,155,0,0) ∨ k = (380,166,0,0) ∨ k = (380,166,1,0) ∨ k = (380,173,0,0) ∨ k = (380,173,2,0) ∨ k = (380,173,3,0) ∨ k = (380,173,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0380.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P380L149S0O0.box = b := Option.some.inj (sourceP380L149S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L149S0O0 p w inside
  · subst k
    have same : P380L149S1O0.box = b := Option.some.inj (sourceP380L149S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L149S1O0 p w inside
  · subst k
    have same : P380L149S2O0.box = b := Option.some.inj (sourceP380L149S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L149S2O0 p w inside
  · subst k
    have same : P380L149S3O0.box = b := Option.some.inj (sourceP380L149S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L149S3O0 p w inside
  · subst k
    have same : P380L150S0O0.box = b := Option.some.inj (sourceP380L150S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L150S0O0 p w inside
  · subst k
    have same : P380L150S1O0.box = b := Option.some.inj (sourceP380L150S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L150S1O0 p w inside
  · subst k
    have same : P380L150S2O0.box = b := Option.some.inj (sourceP380L150S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L150S2O0 p w inside
  · subst k
    have same : P380L150S3O0.box = b := Option.some.inj (sourceP380L150S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L150S3O0 p w inside
  · subst k
    have same : P380L150S4O0.box = b := Option.some.inj (sourceP380L150S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L150S4O0 p w inside
  · subst k
    have same : P380L155S0O0.box = b := Option.some.inj (sourceP380L155S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L155S0O0 p w inside
  · subst k
    have same : P380L166S0O0.box = b := Option.some.inj (sourceP380L166S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L166S0O0 p w inside
  · subst k
    have same : P380L166S1O0.box = b := Option.some.inj (sourceP380L166S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L166S1O0 p w inside
  · subst k
    have same : P380L173S0O0.box = b := Option.some.inj (sourceP380L173S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L173S0O0 p w inside
  · subst k
    have same : P380L173S2O0.box = b := Option.some.inj (sourceP380L173S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L173S2O0 p w inside
  · subst k
    have same : P380L173S3O0.box = b := Option.some.inj (sourceP380L173S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L173S3O0 p w inside
  · subst k
    have same : P380L173S4O0.box = b := Option.some.inj (sourceP380L173S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0000.rowP380L173S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0000
