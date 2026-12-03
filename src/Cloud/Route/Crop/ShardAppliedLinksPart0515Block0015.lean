import Cloud.Route.Crop.AppliedLinksPart0515Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,2087,4,0),P515L2087S4O0.box),((515,2087,5,0),P515L2087S5O0.box),((515,2122,3,0),P515L2122S3O0.box),((515,2147,12,0),P515L2147S12O0.box),((515,2153,2,0),P515L2153S2O0.box),((515,2153,4,0),P515L2153S4O0.box),((515,2154,2,0),P515L2154S2O0.box),((515,2154,6,0),P515L2154S6O0.box),((515,2173,3,0),P515L2173S3O0.box),((515,2177,0,0),P515L2177S0O0.box),((515,2177,1,0),P515L2177S1O0.box),((515,2177,2,0),P515L2177S2O0.box),((515,2177,3,0),P515L2177S3O0.box),((515,2177,4,0),P515L2177S4O0.box),((515,2177,5,0),P515L2177S5O0.box),((515,2177,6,0),P515L2177S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L2087S4O0 : source (515,2087,4,0) = some P515L2087S4O0.box := by decide +kernel
theorem sourceP515L2087S5O0 : source (515,2087,5,0) = some P515L2087S5O0.box := by decide +kernel
theorem sourceP515L2122S3O0 : source (515,2122,3,0) = some P515L2122S3O0.box := by decide +kernel
theorem sourceP515L2147S12O0 : source (515,2147,12,0) = some P515L2147S12O0.box := by decide +kernel
theorem sourceP515L2153S2O0 : source (515,2153,2,0) = some P515L2153S2O0.box := by decide +kernel
theorem sourceP515L2153S4O0 : source (515,2153,4,0) = some P515L2153S4O0.box := by decide +kernel
theorem sourceP515L2154S2O0 : source (515,2154,2,0) = some P515L2154S2O0.box := by decide +kernel
theorem sourceP515L2154S6O0 : source (515,2154,6,0) = some P515L2154S6O0.box := by decide +kernel
theorem sourceP515L2173S3O0 : source (515,2173,3,0) = some P515L2173S3O0.box := by decide +kernel
theorem sourceP515L2177S0O0 : source (515,2177,0,0) = some P515L2177S0O0.box := by decide +kernel
theorem sourceP515L2177S1O0 : source (515,2177,1,0) = some P515L2177S1O0.box := by decide +kernel
theorem sourceP515L2177S2O0 : source (515,2177,2,0) = some P515L2177S2O0.box := by decide +kernel
theorem sourceP515L2177S3O0 : source (515,2177,3,0) = some P515L2177S3O0.box := by decide +kernel
theorem sourceP515L2177S4O0 : source (515,2177,4,0) = some P515L2177S4O0.box := by decide +kernel
theorem sourceP515L2177S5O0 : source (515,2177,5,0) = some P515L2177S5O0.box := by decide +kernel
theorem sourceP515L2177S6O0 : source (515,2177,6,0) = some P515L2177S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,2087,4,0) ∨ k = (515,2087,5,0) ∨ k = (515,2122,3,0) ∨ k = (515,2147,12,0) ∨ k = (515,2153,2,0) ∨ k = (515,2153,4,0) ∨ k = (515,2154,2,0) ∨ k = (515,2154,6,0) ∨ k = (515,2173,3,0) ∨ k = (515,2177,0,0) ∨ k = (515,2177,1,0) ∨ k = (515,2177,2,0) ∨ k = (515,2177,3,0) ∨ k = (515,2177,4,0) ∨ k = (515,2177,5,0) ∨ k = (515,2177,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L2087S4O0.box = b := Option.some.inj (sourceP515L2087S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2087S4O0 p w inside
  · subst k
    have same : P515L2087S5O0.box = b := Option.some.inj (sourceP515L2087S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2087S5O0 p w inside
  · subst k
    have same : P515L2122S3O0.box = b := Option.some.inj (sourceP515L2122S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2122S3O0 p w inside
  · subst k
    have same : P515L2147S12O0.box = b := Option.some.inj (sourceP515L2147S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2147S12O0 p w inside
  · subst k
    have same : P515L2153S2O0.box = b := Option.some.inj (sourceP515L2153S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2153S2O0 p w inside
  · subst k
    have same : P515L2153S4O0.box = b := Option.some.inj (sourceP515L2153S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2153S4O0 p w inside
  · subst k
    have same : P515L2154S2O0.box = b := Option.some.inj (sourceP515L2154S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2154S2O0 p w inside
  · subst k
    have same : P515L2154S6O0.box = b := Option.some.inj (sourceP515L2154S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2154S6O0 p w inside
  · subst k
    have same : P515L2173S3O0.box = b := Option.some.inj (sourceP515L2173S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2173S3O0 p w inside
  · subst k
    have same : P515L2177S0O0.box = b := Option.some.inj (sourceP515L2177S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2177S0O0 p w inside
  · subst k
    have same : P515L2177S1O0.box = b := Option.some.inj (sourceP515L2177S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2177S1O0 p w inside
  · subst k
    have same : P515L2177S2O0.box = b := Option.some.inj (sourceP515L2177S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2177S2O0 p w inside
  · subst k
    have same : P515L2177S3O0.box = b := Option.some.inj (sourceP515L2177S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2177S3O0 p w inside
  · subst k
    have same : P515L2177S4O0.box = b := Option.some.inj (sourceP515L2177S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2177S4O0 p w inside
  · subst k
    have same : P515L2177S5O0.box = b := Option.some.inj (sourceP515L2177S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2177S5O0 p w inside
  · subst k
    have same : P515L2177S6O0.box = b := Option.some.inj (sourceP515L2177S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0015.rowP515L2177S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0015
