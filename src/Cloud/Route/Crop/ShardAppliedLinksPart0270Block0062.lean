import Cloud.Route.Crop.AppliedLinksPart0270Block0062
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0062
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,18055,0,0),P270L18055S0O0.box),((270,18055,5,0),P270L18055S5O0.box),((270,18055,7,0),P270L18055S7O0.box),((270,18296,0,0),P270L18296S0O0.box),((270,18394,0,0),P270L18394S0O0.box),((270,18412,0,0),P270L18412S0O0.box),((270,18412,3,0),P270L18412S3O0.box),((270,18412,4,0),P270L18412S4O0.box),((270,18420,7,0),P270L18420S7O0.box),((270,18429,0,0),P270L18429S0O0.box),((270,18429,9,0),P270L18429S9O0.box),((270,18644,0,0),P270L18644S0O0.box),((270,18644,1,0),P270L18644S1O0.box),((270,18800,2,0),P270L18800S2O0.box),((270,18806,1,0),P270L18806S1O0.box),((270,18806,4,0),P270L18806S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L18055S0O0 : source (270,18055,0,0) = some P270L18055S0O0.box := by decide +kernel
theorem sourceP270L18055S5O0 : source (270,18055,5,0) = some P270L18055S5O0.box := by decide +kernel
theorem sourceP270L18055S7O0 : source (270,18055,7,0) = some P270L18055S7O0.box := by decide +kernel
theorem sourceP270L18296S0O0 : source (270,18296,0,0) = some P270L18296S0O0.box := by decide +kernel
theorem sourceP270L18394S0O0 : source (270,18394,0,0) = some P270L18394S0O0.box := by decide +kernel
theorem sourceP270L18412S0O0 : source (270,18412,0,0) = some P270L18412S0O0.box := by decide +kernel
theorem sourceP270L18412S3O0 : source (270,18412,3,0) = some P270L18412S3O0.box := by decide +kernel
theorem sourceP270L18412S4O0 : source (270,18412,4,0) = some P270L18412S4O0.box := by decide +kernel
theorem sourceP270L18420S7O0 : source (270,18420,7,0) = some P270L18420S7O0.box := by decide +kernel
theorem sourceP270L18429S0O0 : source (270,18429,0,0) = some P270L18429S0O0.box := by decide +kernel
theorem sourceP270L18429S9O0 : source (270,18429,9,0) = some P270L18429S9O0.box := by decide +kernel
theorem sourceP270L18644S0O0 : source (270,18644,0,0) = some P270L18644S0O0.box := by decide +kernel
theorem sourceP270L18644S1O0 : source (270,18644,1,0) = some P270L18644S1O0.box := by decide +kernel
theorem sourceP270L18800S2O0 : source (270,18800,2,0) = some P270L18800S2O0.box := by decide +kernel
theorem sourceP270L18806S1O0 : source (270,18806,1,0) = some P270L18806S1O0.box := by decide +kernel
theorem sourceP270L18806S4O0 : source (270,18806,4,0) = some P270L18806S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,18055,0,0) ∨ k = (270,18055,5,0) ∨ k = (270,18055,7,0) ∨ k = (270,18296,0,0) ∨ k = (270,18394,0,0) ∨ k = (270,18412,0,0) ∨ k = (270,18412,3,0) ∨ k = (270,18412,4,0) ∨ k = (270,18420,7,0) ∨ k = (270,18429,0,0) ∨ k = (270,18429,9,0) ∨ k = (270,18644,0,0) ∨ k = (270,18644,1,0) ∨ k = (270,18800,2,0) ∨ k = (270,18806,1,0) ∨ k = (270,18806,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L18055S0O0.box = b := Option.some.inj (sourceP270L18055S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18055S0O0 p w inside
  · subst k
    have same : P270L18055S5O0.box = b := Option.some.inj (sourceP270L18055S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18055S5O0 p w inside
  · subst k
    have same : P270L18055S7O0.box = b := Option.some.inj (sourceP270L18055S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18055S7O0 p w inside
  · subst k
    have same : P270L18296S0O0.box = b := Option.some.inj (sourceP270L18296S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18296S0O0 p w inside
  · subst k
    have same : P270L18394S0O0.box = b := Option.some.inj (sourceP270L18394S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18394S0O0 p w inside
  · subst k
    have same : P270L18412S0O0.box = b := Option.some.inj (sourceP270L18412S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18412S0O0 p w inside
  · subst k
    have same : P270L18412S3O0.box = b := Option.some.inj (sourceP270L18412S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18412S3O0 p w inside
  · subst k
    have same : P270L18412S4O0.box = b := Option.some.inj (sourceP270L18412S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18412S4O0 p w inside
  · subst k
    have same : P270L18420S7O0.box = b := Option.some.inj (sourceP270L18420S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18420S7O0 p w inside
  · subst k
    have same : P270L18429S0O0.box = b := Option.some.inj (sourceP270L18429S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18429S0O0 p w inside
  · subst k
    have same : P270L18429S9O0.box = b := Option.some.inj (sourceP270L18429S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18429S9O0 p w inside
  · subst k
    have same : P270L18644S0O0.box = b := Option.some.inj (sourceP270L18644S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18644S0O0 p w inside
  · subst k
    have same : P270L18644S1O0.box = b := Option.some.inj (sourceP270L18644S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18644S1O0 p w inside
  · subst k
    have same : P270L18800S2O0.box = b := Option.some.inj (sourceP270L18800S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18800S2O0 p w inside
  · subst k
    have same : P270L18806S1O0.box = b := Option.some.inj (sourceP270L18806S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18806S1O0 p w inside
  · subst k
    have same : P270L18806S4O0.box = b := Option.some.inj (sourceP270L18806S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0062.rowP270L18806S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0062
