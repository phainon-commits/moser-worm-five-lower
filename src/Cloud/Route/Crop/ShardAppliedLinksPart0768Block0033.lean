import Cloud.Route.Crop.AppliedLinksPart0768Block0033
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,19076,16,0),P768L19076S16O0.box),((768,19076,17,0),P768L19076S17O0.box),((768,19076,18,0),P768L19076S18O0.box),((768,19105,0,0),P768L19105S0O0.box),((768,19105,2,0),P768L19105S2O0.box),((768,19105,3,0),P768L19105S3O0.box),((768,19105,4,0),P768L19105S4O0.box),((768,19113,0,0),P768L19113S0O0.box),((768,19124,0,0),P768L19124S0O0.box),((768,19124,2,0),P768L19124S2O0.box),((768,19124,9,0),P768L19124S9O0.box),((768,19124,11,0),P768L19124S11O0.box),((768,19124,12,0),P768L19124S12O0.box),((768,19124,13,0),P768L19124S13O0.box),((768,19124,14,0),P768L19124S14O0.box),((768,19124,17,0),P768L19124S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L19076S16O0 : source (768,19076,16,0) = some P768L19076S16O0.box := by decide +kernel
theorem sourceP768L19076S17O0 : source (768,19076,17,0) = some P768L19076S17O0.box := by decide +kernel
theorem sourceP768L19076S18O0 : source (768,19076,18,0) = some P768L19076S18O0.box := by decide +kernel
theorem sourceP768L19105S0O0 : source (768,19105,0,0) = some P768L19105S0O0.box := by decide +kernel
theorem sourceP768L19105S2O0 : source (768,19105,2,0) = some P768L19105S2O0.box := by decide +kernel
theorem sourceP768L19105S3O0 : source (768,19105,3,0) = some P768L19105S3O0.box := by decide +kernel
theorem sourceP768L19105S4O0 : source (768,19105,4,0) = some P768L19105S4O0.box := by decide +kernel
theorem sourceP768L19113S0O0 : source (768,19113,0,0) = some P768L19113S0O0.box := by decide +kernel
theorem sourceP768L19124S0O0 : source (768,19124,0,0) = some P768L19124S0O0.box := by decide +kernel
theorem sourceP768L19124S2O0 : source (768,19124,2,0) = some P768L19124S2O0.box := by decide +kernel
theorem sourceP768L19124S9O0 : source (768,19124,9,0) = some P768L19124S9O0.box := by decide +kernel
theorem sourceP768L19124S11O0 : source (768,19124,11,0) = some P768L19124S11O0.box := by decide +kernel
theorem sourceP768L19124S12O0 : source (768,19124,12,0) = some P768L19124S12O0.box := by decide +kernel
theorem sourceP768L19124S13O0 : source (768,19124,13,0) = some P768L19124S13O0.box := by decide +kernel
theorem sourceP768L19124S14O0 : source (768,19124,14,0) = some P768L19124S14O0.box := by decide +kernel
theorem sourceP768L19124S17O0 : source (768,19124,17,0) = some P768L19124S17O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,19076,16,0) ∨ k = (768,19076,17,0) ∨ k = (768,19076,18,0) ∨ k = (768,19105,0,0) ∨ k = (768,19105,2,0) ∨ k = (768,19105,3,0) ∨ k = (768,19105,4,0) ∨ k = (768,19113,0,0) ∨ k = (768,19124,0,0) ∨ k = (768,19124,2,0) ∨ k = (768,19124,9,0) ∨ k = (768,19124,11,0) ∨ k = (768,19124,12,0) ∨ k = (768,19124,13,0) ∨ k = (768,19124,14,0) ∨ k = (768,19124,17,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L19076S16O0.box = b := Option.some.inj (sourceP768L19076S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19076S16O0 p w inside
  · subst k
    have same : P768L19076S17O0.box = b := Option.some.inj (sourceP768L19076S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19076S17O0 p w inside
  · subst k
    have same : P768L19076S18O0.box = b := Option.some.inj (sourceP768L19076S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19076S18O0 p w inside
  · subst k
    have same : P768L19105S0O0.box = b := Option.some.inj (sourceP768L19105S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19105S0O0 p w inside
  · subst k
    have same : P768L19105S2O0.box = b := Option.some.inj (sourceP768L19105S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19105S2O0 p w inside
  · subst k
    have same : P768L19105S3O0.box = b := Option.some.inj (sourceP768L19105S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19105S3O0 p w inside
  · subst k
    have same : P768L19105S4O0.box = b := Option.some.inj (sourceP768L19105S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19105S4O0 p w inside
  · subst k
    have same : P768L19113S0O0.box = b := Option.some.inj (sourceP768L19113S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19113S0O0 p w inside
  · subst k
    have same : P768L19124S0O0.box = b := Option.some.inj (sourceP768L19124S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19124S0O0 p w inside
  · subst k
    have same : P768L19124S2O0.box = b := Option.some.inj (sourceP768L19124S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19124S2O0 p w inside
  · subst k
    have same : P768L19124S9O0.box = b := Option.some.inj (sourceP768L19124S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19124S9O0 p w inside
  · subst k
    have same : P768L19124S11O0.box = b := Option.some.inj (sourceP768L19124S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19124S11O0 p w inside
  · subst k
    have same : P768L19124S12O0.box = b := Option.some.inj (sourceP768L19124S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19124S12O0 p w inside
  · subst k
    have same : P768L19124S13O0.box = b := Option.some.inj (sourceP768L19124S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19124S13O0 p w inside
  · subst k
    have same : P768L19124S14O0.box = b := Option.some.inj (sourceP768L19124S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19124S14O0 p w inside
  · subst k
    have same : P768L19124S17O0.box = b := Option.some.inj (sourceP768L19124S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0033.rowP768L19124S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0033
