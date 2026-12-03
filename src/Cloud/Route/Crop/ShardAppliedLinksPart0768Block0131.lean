import Cloud.Route.Crop.AppliedLinksPart0768Block0131
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0131
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27569,8,0),P768L27569S8O0.box),((768,27569,9,0),P768L27569S9O0.box),((768,27569,10,0),P768L27569S10O0.box),((768,27569,11,0),P768L27569S11O0.box),((768,27569,14,0),P768L27569S14O0.box),((768,27569,16,0),P768L27569S16O0.box),((768,27569,17,0),P768L27569S17O0.box),((768,27569,18,0),P768L27569S18O0.box),((768,27569,19,0),P768L27569S19O0.box),((768,27571,0,0),P768L27571S0O0.box),((768,27571,1,0),P768L27571S1O0.box),((768,27572,1,0),P768L27572S1O0.box),((768,27575,0,0),P768L27575S0O0.box),((768,27575,1,0),P768L27575S1O0.box),((768,27575,5,0),P768L27575S5O0.box),((768,27575,6,0),P768L27575S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27569S8O0 : source (768,27569,8,0) = some P768L27569S8O0.box := by decide +kernel
theorem sourceP768L27569S9O0 : source (768,27569,9,0) = some P768L27569S9O0.box := by decide +kernel
theorem sourceP768L27569S10O0 : source (768,27569,10,0) = some P768L27569S10O0.box := by decide +kernel
theorem sourceP768L27569S11O0 : source (768,27569,11,0) = some P768L27569S11O0.box := by decide +kernel
theorem sourceP768L27569S14O0 : source (768,27569,14,0) = some P768L27569S14O0.box := by decide +kernel
theorem sourceP768L27569S16O0 : source (768,27569,16,0) = some P768L27569S16O0.box := by decide +kernel
theorem sourceP768L27569S17O0 : source (768,27569,17,0) = some P768L27569S17O0.box := by decide +kernel
theorem sourceP768L27569S18O0 : source (768,27569,18,0) = some P768L27569S18O0.box := by decide +kernel
theorem sourceP768L27569S19O0 : source (768,27569,19,0) = some P768L27569S19O0.box := by decide +kernel
theorem sourceP768L27571S0O0 : source (768,27571,0,0) = some P768L27571S0O0.box := by decide +kernel
theorem sourceP768L27571S1O0 : source (768,27571,1,0) = some P768L27571S1O0.box := by decide +kernel
theorem sourceP768L27572S1O0 : source (768,27572,1,0) = some P768L27572S1O0.box := by decide +kernel
theorem sourceP768L27575S0O0 : source (768,27575,0,0) = some P768L27575S0O0.box := by decide +kernel
theorem sourceP768L27575S1O0 : source (768,27575,1,0) = some P768L27575S1O0.box := by decide +kernel
theorem sourceP768L27575S5O0 : source (768,27575,5,0) = some P768L27575S5O0.box := by decide +kernel
theorem sourceP768L27575S6O0 : source (768,27575,6,0) = some P768L27575S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27569,8,0) ∨ k = (768,27569,9,0) ∨ k = (768,27569,10,0) ∨ k = (768,27569,11,0) ∨ k = (768,27569,14,0) ∨ k = (768,27569,16,0) ∨ k = (768,27569,17,0) ∨ k = (768,27569,18,0) ∨ k = (768,27569,19,0) ∨ k = (768,27571,0,0) ∨ k = (768,27571,1,0) ∨ k = (768,27572,1,0) ∨ k = (768,27575,0,0) ∨ k = (768,27575,1,0) ∨ k = (768,27575,5,0) ∨ k = (768,27575,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27569S8O0.box = b := Option.some.inj (sourceP768L27569S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27569S8O0 p w inside
  · subst k
    have same : P768L27569S9O0.box = b := Option.some.inj (sourceP768L27569S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27569S9O0 p w inside
  · subst k
    have same : P768L27569S10O0.box = b := Option.some.inj (sourceP768L27569S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27569S10O0 p w inside
  · subst k
    have same : P768L27569S11O0.box = b := Option.some.inj (sourceP768L27569S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27569S11O0 p w inside
  · subst k
    have same : P768L27569S14O0.box = b := Option.some.inj (sourceP768L27569S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27569S14O0 p w inside
  · subst k
    have same : P768L27569S16O0.box = b := Option.some.inj (sourceP768L27569S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27569S16O0 p w inside
  · subst k
    have same : P768L27569S17O0.box = b := Option.some.inj (sourceP768L27569S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27569S17O0 p w inside
  · subst k
    have same : P768L27569S18O0.box = b := Option.some.inj (sourceP768L27569S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27569S18O0 p w inside
  · subst k
    have same : P768L27569S19O0.box = b := Option.some.inj (sourceP768L27569S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27569S19O0 p w inside
  · subst k
    have same : P768L27571S0O0.box = b := Option.some.inj (sourceP768L27571S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27571S0O0 p w inside
  · subst k
    have same : P768L27571S1O0.box = b := Option.some.inj (sourceP768L27571S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27571S1O0 p w inside
  · subst k
    have same : P768L27572S1O0.box = b := Option.some.inj (sourceP768L27572S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27572S1O0 p w inside
  · subst k
    have same : P768L27575S0O0.box = b := Option.some.inj (sourceP768L27575S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27575S0O0 p w inside
  · subst k
    have same : P768L27575S1O0.box = b := Option.some.inj (sourceP768L27575S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27575S1O0 p w inside
  · subst k
    have same : P768L27575S5O0.box = b := Option.some.inj (sourceP768L27575S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27575S5O0 p w inside
  · subst k
    have same : P768L27575S6O0.box = b := Option.some.inj (sourceP768L27575S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0131.rowP768L27575S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0131
