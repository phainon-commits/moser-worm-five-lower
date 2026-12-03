import Cloud.Route.Crop.AppliedLinksPart0906Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0906Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((906,105,0,0),P906L105S0O0.box),((906,105,1,0),P906L105S1O0.box),((906,105,2,0),P906L105S2O0.box),((906,105,3,0),P906L105S3O0.box),((906,105,6,0),P906L105S6O0.box),((906,105,7,0),P906L105S7O0.box),((906,105,8,0),P906L105S8O0.box),((906,105,9,0),P906L105S9O0.box),((906,105,10,0),P906L105S10O0.box),((906,105,11,0),P906L105S11O0.box),((906,105,12,0),P906L105S12O0.box),((906,123,0,0),P906L123S0O0.box),((906,136,2,0),P906L136S2O0.box),((906,136,3,0),P906L136S3O0.box),((906,136,4,0),P906L136S4O0.box),((906,136,5,0),P906L136S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP906L105S0O0 : source (906,105,0,0) = some P906L105S0O0.box := by decide +kernel
theorem sourceP906L105S1O0 : source (906,105,1,0) = some P906L105S1O0.box := by decide +kernel
theorem sourceP906L105S2O0 : source (906,105,2,0) = some P906L105S2O0.box := by decide +kernel
theorem sourceP906L105S3O0 : source (906,105,3,0) = some P906L105S3O0.box := by decide +kernel
theorem sourceP906L105S6O0 : source (906,105,6,0) = some P906L105S6O0.box := by decide +kernel
theorem sourceP906L105S7O0 : source (906,105,7,0) = some P906L105S7O0.box := by decide +kernel
theorem sourceP906L105S8O0 : source (906,105,8,0) = some P906L105S8O0.box := by decide +kernel
theorem sourceP906L105S9O0 : source (906,105,9,0) = some P906L105S9O0.box := by decide +kernel
theorem sourceP906L105S10O0 : source (906,105,10,0) = some P906L105S10O0.box := by decide +kernel
theorem sourceP906L105S11O0 : source (906,105,11,0) = some P906L105S11O0.box := by decide +kernel
theorem sourceP906L105S12O0 : source (906,105,12,0) = some P906L105S12O0.box := by decide +kernel
theorem sourceP906L123S0O0 : source (906,123,0,0) = some P906L123S0O0.box := by decide +kernel
theorem sourceP906L136S2O0 : source (906,136,2,0) = some P906L136S2O0.box := by decide +kernel
theorem sourceP906L136S3O0 : source (906,136,3,0) = some P906L136S3O0.box := by decide +kernel
theorem sourceP906L136S4O0 : source (906,136,4,0) = some P906L136S4O0.box := by decide +kernel
theorem sourceP906L136S5O0 : source (906,136,5,0) = some P906L136S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (906,105,0,0) ∨ k = (906,105,1,0) ∨ k = (906,105,2,0) ∨ k = (906,105,3,0) ∨ k = (906,105,6,0) ∨ k = (906,105,7,0) ∨ k = (906,105,8,0) ∨ k = (906,105,9,0) ∨ k = (906,105,10,0) ∨ k = (906,105,11,0) ∨ k = (906,105,12,0) ∨ k = (906,123,0,0) ∨ k = (906,136,2,0) ∨ k = (906,136,3,0) ∨ k = (906,136,4,0) ∨ k = (906,136,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0906.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P906L105S0O0.box = b := Option.some.inj (sourceP906L105S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S0O0 p w inside
  · subst k
    have same : P906L105S1O0.box = b := Option.some.inj (sourceP906L105S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S1O0 p w inside
  · subst k
    have same : P906L105S2O0.box = b := Option.some.inj (sourceP906L105S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S2O0 p w inside
  · subst k
    have same : P906L105S3O0.box = b := Option.some.inj (sourceP906L105S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S3O0 p w inside
  · subst k
    have same : P906L105S6O0.box = b := Option.some.inj (sourceP906L105S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S6O0 p w inside
  · subst k
    have same : P906L105S7O0.box = b := Option.some.inj (sourceP906L105S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S7O0 p w inside
  · subst k
    have same : P906L105S8O0.box = b := Option.some.inj (sourceP906L105S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S8O0 p w inside
  · subst k
    have same : P906L105S9O0.box = b := Option.some.inj (sourceP906L105S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S9O0 p w inside
  · subst k
    have same : P906L105S10O0.box = b := Option.some.inj (sourceP906L105S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S10O0 p w inside
  · subst k
    have same : P906L105S11O0.box = b := Option.some.inj (sourceP906L105S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S11O0 p w inside
  · subst k
    have same : P906L105S12O0.box = b := Option.some.inj (sourceP906L105S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L105S12O0 p w inside
  · subst k
    have same : P906L123S0O0.box = b := Option.some.inj (sourceP906L123S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L123S0O0 p w inside
  · subst k
    have same : P906L136S2O0.box = b := Option.some.inj (sourceP906L136S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L136S2O0 p w inside
  · subst k
    have same : P906L136S3O0.box = b := Option.some.inj (sourceP906L136S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L136S3O0 p w inside
  · subst k
    have same : P906L136S4O0.box = b := Option.some.inj (sourceP906L136S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L136S4O0 p w inside
  · subst k
    have same : P906L136S5O0.box = b := Option.some.inj (sourceP906L136S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0000.rowP906L136S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0906Block0000
