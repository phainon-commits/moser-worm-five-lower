import Cloud.Route.Crop.AppliedLinksPart0880Block0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,15758,0,0),P880L15758S0O0.box),((880,15758,1,0),P880L15758S1O0.box),((880,15980,0,0),P880L15980S0O0.box),((880,15980,1,0),P880L15980S1O0.box),((880,16373,0,0),P880L16373S0O0.box),((880,16436,0,0),P880L16436S0O0.box),((880,16436,1,0),P880L16436S1O0.box),((880,16436,2,0),P880L16436S2O0.box),((880,16436,3,0),P880L16436S3O0.box),((880,17041,0,0),P880L17041S0O0.box),((880,17041,1,0),P880L17041S1O0.box),((880,17041,2,0),P880L17041S2O0.box),((880,17041,3,0),P880L17041S3O0.box),((880,17041,4,0),P880L17041S4O0.box),((880,17045,0,0),P880L17045S0O0.box),((880,17091,0,0),P880L17091S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L15758S0O0 : source (880,15758,0,0) = some P880L15758S0O0.box := by decide +kernel
theorem sourceP880L15758S1O0 : source (880,15758,1,0) = some P880L15758S1O0.box := by decide +kernel
theorem sourceP880L15980S0O0 : source (880,15980,0,0) = some P880L15980S0O0.box := by decide +kernel
theorem sourceP880L15980S1O0 : source (880,15980,1,0) = some P880L15980S1O0.box := by decide +kernel
theorem sourceP880L16373S0O0 : source (880,16373,0,0) = some P880L16373S0O0.box := by decide +kernel
theorem sourceP880L16436S0O0 : source (880,16436,0,0) = some P880L16436S0O0.box := by decide +kernel
theorem sourceP880L16436S1O0 : source (880,16436,1,0) = some P880L16436S1O0.box := by decide +kernel
theorem sourceP880L16436S2O0 : source (880,16436,2,0) = some P880L16436S2O0.box := by decide +kernel
theorem sourceP880L16436S3O0 : source (880,16436,3,0) = some P880L16436S3O0.box := by decide +kernel
theorem sourceP880L17041S0O0 : source (880,17041,0,0) = some P880L17041S0O0.box := by decide +kernel
theorem sourceP880L17041S1O0 : source (880,17041,1,0) = some P880L17041S1O0.box := by decide +kernel
theorem sourceP880L17041S2O0 : source (880,17041,2,0) = some P880L17041S2O0.box := by decide +kernel
theorem sourceP880L17041S3O0 : source (880,17041,3,0) = some P880L17041S3O0.box := by decide +kernel
theorem sourceP880L17041S4O0 : source (880,17041,4,0) = some P880L17041S4O0.box := by decide +kernel
theorem sourceP880L17045S0O0 : source (880,17045,0,0) = some P880L17045S0O0.box := by decide +kernel
theorem sourceP880L17091S0O0 : source (880,17091,0,0) = some P880L17091S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,15758,0,0) ∨ k = (880,15758,1,0) ∨ k = (880,15980,0,0) ∨ k = (880,15980,1,0) ∨ k = (880,16373,0,0) ∨ k = (880,16436,0,0) ∨ k = (880,16436,1,0) ∨ k = (880,16436,2,0) ∨ k = (880,16436,3,0) ∨ k = (880,17041,0,0) ∨ k = (880,17041,1,0) ∨ k = (880,17041,2,0) ∨ k = (880,17041,3,0) ∨ k = (880,17041,4,0) ∨ k = (880,17045,0,0) ∨ k = (880,17091,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L15758S0O0.box = b := Option.some.inj (sourceP880L15758S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L15758S0O0 p w inside
  · subst k
    have same : P880L15758S1O0.box = b := Option.some.inj (sourceP880L15758S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L15758S1O0 p w inside
  · subst k
    have same : P880L15980S0O0.box = b := Option.some.inj (sourceP880L15980S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L15980S0O0 p w inside
  · subst k
    have same : P880L15980S1O0.box = b := Option.some.inj (sourceP880L15980S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L15980S1O0 p w inside
  · subst k
    have same : P880L16373S0O0.box = b := Option.some.inj (sourceP880L16373S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L16373S0O0 p w inside
  · subst k
    have same : P880L16436S0O0.box = b := Option.some.inj (sourceP880L16436S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L16436S0O0 p w inside
  · subst k
    have same : P880L16436S1O0.box = b := Option.some.inj (sourceP880L16436S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L16436S1O0 p w inside
  · subst k
    have same : P880L16436S2O0.box = b := Option.some.inj (sourceP880L16436S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L16436S2O0 p w inside
  · subst k
    have same : P880L16436S3O0.box = b := Option.some.inj (sourceP880L16436S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L16436S3O0 p w inside
  · subst k
    have same : P880L17041S0O0.box = b := Option.some.inj (sourceP880L17041S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L17041S0O0 p w inside
  · subst k
    have same : P880L17041S1O0.box = b := Option.some.inj (sourceP880L17041S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L17041S1O0 p w inside
  · subst k
    have same : P880L17041S2O0.box = b := Option.some.inj (sourceP880L17041S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L17041S2O0 p w inside
  · subst k
    have same : P880L17041S3O0.box = b := Option.some.inj (sourceP880L17041S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L17041S3O0 p w inside
  · subst k
    have same : P880L17041S4O0.box = b := Option.some.inj (sourceP880L17041S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L17041S4O0 p w inside
  · subst k
    have same : P880L17045S0O0.box = b := Option.some.inj (sourceP880L17045S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L17045S0O0 p w inside
  · subst k
    have same : P880L17091S0O0.box = b := Option.some.inj (sourceP880L17091S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0031.rowP880L17091S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0031
