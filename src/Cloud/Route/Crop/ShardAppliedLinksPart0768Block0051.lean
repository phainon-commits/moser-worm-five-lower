import Cloud.Route.Crop.AppliedLinksPart0768Block0051
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0051
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23449,13,0),P768L23449S13O0.box),((768,23449,14,0),P768L23449S14O0.box),((768,23449,17,0),P768L23449S17O0.box),((768,23449,18,0),P768L23449S18O0.box),((768,23449,19,0),P768L23449S19O0.box),((768,23449,20,0),P768L23449S20O0.box),((768,23449,23,0),P768L23449S23O0.box),((768,23467,0,0),P768L23467S0O0.box),((768,23467,1,0),P768L23467S1O0.box),((768,23467,3,0),P768L23467S3O0.box),((768,23483,0,0),P768L23483S0O0.box),((768,23483,1,0),P768L23483S1O0.box),((768,23483,3,0),P768L23483S3O0.box),((768,23483,6,0),P768L23483S6O0.box),((768,23483,12,0),P768L23483S12O0.box),((768,23508,0,0),P768L23508S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23449S13O0 : source (768,23449,13,0) = some P768L23449S13O0.box := by decide +kernel
theorem sourceP768L23449S14O0 : source (768,23449,14,0) = some P768L23449S14O0.box := by decide +kernel
theorem sourceP768L23449S17O0 : source (768,23449,17,0) = some P768L23449S17O0.box := by decide +kernel
theorem sourceP768L23449S18O0 : source (768,23449,18,0) = some P768L23449S18O0.box := by decide +kernel
theorem sourceP768L23449S19O0 : source (768,23449,19,0) = some P768L23449S19O0.box := by decide +kernel
theorem sourceP768L23449S20O0 : source (768,23449,20,0) = some P768L23449S20O0.box := by decide +kernel
theorem sourceP768L23449S23O0 : source (768,23449,23,0) = some P768L23449S23O0.box := by decide +kernel
theorem sourceP768L23467S0O0 : source (768,23467,0,0) = some P768L23467S0O0.box := by decide +kernel
theorem sourceP768L23467S1O0 : source (768,23467,1,0) = some P768L23467S1O0.box := by decide +kernel
theorem sourceP768L23467S3O0 : source (768,23467,3,0) = some P768L23467S3O0.box := by decide +kernel
theorem sourceP768L23483S0O0 : source (768,23483,0,0) = some P768L23483S0O0.box := by decide +kernel
theorem sourceP768L23483S1O0 : source (768,23483,1,0) = some P768L23483S1O0.box := by decide +kernel
theorem sourceP768L23483S3O0 : source (768,23483,3,0) = some P768L23483S3O0.box := by decide +kernel
theorem sourceP768L23483S6O0 : source (768,23483,6,0) = some P768L23483S6O0.box := by decide +kernel
theorem sourceP768L23483S12O0 : source (768,23483,12,0) = some P768L23483S12O0.box := by decide +kernel
theorem sourceP768L23508S0O0 : source (768,23508,0,0) = some P768L23508S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23449,13,0) ∨ k = (768,23449,14,0) ∨ k = (768,23449,17,0) ∨ k = (768,23449,18,0) ∨ k = (768,23449,19,0) ∨ k = (768,23449,20,0) ∨ k = (768,23449,23,0) ∨ k = (768,23467,0,0) ∨ k = (768,23467,1,0) ∨ k = (768,23467,3,0) ∨ k = (768,23483,0,0) ∨ k = (768,23483,1,0) ∨ k = (768,23483,3,0) ∨ k = (768,23483,6,0) ∨ k = (768,23483,12,0) ∨ k = (768,23508,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23449S13O0.box = b := Option.some.inj (sourceP768L23449S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23449S13O0 p w inside
  · subst k
    have same : P768L23449S14O0.box = b := Option.some.inj (sourceP768L23449S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23449S14O0 p w inside
  · subst k
    have same : P768L23449S17O0.box = b := Option.some.inj (sourceP768L23449S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23449S17O0 p w inside
  · subst k
    have same : P768L23449S18O0.box = b := Option.some.inj (sourceP768L23449S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23449S18O0 p w inside
  · subst k
    have same : P768L23449S19O0.box = b := Option.some.inj (sourceP768L23449S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23449S19O0 p w inside
  · subst k
    have same : P768L23449S20O0.box = b := Option.some.inj (sourceP768L23449S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23449S20O0 p w inside
  · subst k
    have same : P768L23449S23O0.box = b := Option.some.inj (sourceP768L23449S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23449S23O0 p w inside
  · subst k
    have same : P768L23467S0O0.box = b := Option.some.inj (sourceP768L23467S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23467S0O0 p w inside
  · subst k
    have same : P768L23467S1O0.box = b := Option.some.inj (sourceP768L23467S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23467S1O0 p w inside
  · subst k
    have same : P768L23467S3O0.box = b := Option.some.inj (sourceP768L23467S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23467S3O0 p w inside
  · subst k
    have same : P768L23483S0O0.box = b := Option.some.inj (sourceP768L23483S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23483S0O0 p w inside
  · subst k
    have same : P768L23483S1O0.box = b := Option.some.inj (sourceP768L23483S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23483S1O0 p w inside
  · subst k
    have same : P768L23483S3O0.box = b := Option.some.inj (sourceP768L23483S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23483S3O0 p w inside
  · subst k
    have same : P768L23483S6O0.box = b := Option.some.inj (sourceP768L23483S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23483S6O0 p w inside
  · subst k
    have same : P768L23483S12O0.box = b := Option.some.inj (sourceP768L23483S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23483S12O0 p w inside
  · subst k
    have same : P768L23508S0O0.box = b := Option.some.inj (sourceP768L23508S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0051.rowP768L23508S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0051
