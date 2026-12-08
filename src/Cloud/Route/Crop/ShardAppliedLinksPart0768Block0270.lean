import Cloud.Route.Crop.AppliedLinksPart0768Block0270
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0270
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34875,0,0),P768L34875S0O0.box),((768,34875,1,0),P768L34875S1O0.box),((768,34876,27,0),P768L34876S27O0.box),((768,34876,29,0),P768L34876S29O0.box),((768,34877,12,0),P768L34877S12O0.box),((768,34877,25,0),P768L34877S25O0.box),((768,34877,26,0),P768L34877S26O0.box),((768,34877,27,0),P768L34877S27O0.box),((768,34877,28,0),P768L34877S28O0.box),((768,34877,32,0),P768L34877S32O0.box),((768,34877,43,0),P768L34877S43O0.box),((768,34880,24,0),P768L34880S24O0.box),((768,34881,0,0),P768L34881S0O0.box),((768,34881,18,0),P768L34881S18O0.box),((768,34881,20,0),P768L34881S20O0.box),((768,34881,22,0),P768L34881S22O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34875S0O0 : source (768,34875,0,0) = some P768L34875S0O0.box := by decide +kernel
theorem sourceP768L34875S1O0 : source (768,34875,1,0) = some P768L34875S1O0.box := by decide +kernel
theorem sourceP768L34876S27O0 : source (768,34876,27,0) = some P768L34876S27O0.box := by decide +kernel
theorem sourceP768L34876S29O0 : source (768,34876,29,0) = some P768L34876S29O0.box := by decide +kernel
theorem sourceP768L34877S12O0 : source (768,34877,12,0) = some P768L34877S12O0.box := by decide +kernel
theorem sourceP768L34877S25O0 : source (768,34877,25,0) = some P768L34877S25O0.box := by decide +kernel
theorem sourceP768L34877S26O0 : source (768,34877,26,0) = some P768L34877S26O0.box := by decide +kernel
theorem sourceP768L34877S27O0 : source (768,34877,27,0) = some P768L34877S27O0.box := by decide +kernel
theorem sourceP768L34877S28O0 : source (768,34877,28,0) = some P768L34877S28O0.box := by decide +kernel
theorem sourceP768L34877S32O0 : source (768,34877,32,0) = some P768L34877S32O0.box := by decide +kernel
theorem sourceP768L34877S43O0 : source (768,34877,43,0) = some P768L34877S43O0.box := by decide +kernel
theorem sourceP768L34880S24O0 : source (768,34880,24,0) = some P768L34880S24O0.box := by decide +kernel
theorem sourceP768L34881S0O0 : source (768,34881,0,0) = some P768L34881S0O0.box := by decide +kernel
theorem sourceP768L34881S18O0 : source (768,34881,18,0) = some P768L34881S18O0.box := by decide +kernel
theorem sourceP768L34881S20O0 : source (768,34881,20,0) = some P768L34881S20O0.box := by decide +kernel
theorem sourceP768L34881S22O0 : source (768,34881,22,0) = some P768L34881S22O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34875,0,0) ∨ k = (768,34875,1,0) ∨ k = (768,34876,27,0) ∨ k = (768,34876,29,0) ∨ k = (768,34877,12,0) ∨ k = (768,34877,25,0) ∨ k = (768,34877,26,0) ∨ k = (768,34877,27,0) ∨ k = (768,34877,28,0) ∨ k = (768,34877,32,0) ∨ k = (768,34877,43,0) ∨ k = (768,34880,24,0) ∨ k = (768,34881,0,0) ∨ k = (768,34881,18,0) ∨ k = (768,34881,20,0) ∨ k = (768,34881,22,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34875S0O0.box = b := Option.some.inj (sourceP768L34875S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34875S0O0 p w inside
  · subst k
    have same : P768L34875S1O0.box = b := Option.some.inj (sourceP768L34875S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34875S1O0 p w inside
  · subst k
    have same : P768L34876S27O0.box = b := Option.some.inj (sourceP768L34876S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34876S27O0 p w inside
  · subst k
    have same : P768L34876S29O0.box = b := Option.some.inj (sourceP768L34876S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34876S29O0 p w inside
  · subst k
    have same : P768L34877S12O0.box = b := Option.some.inj (sourceP768L34877S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34877S12O0 p w inside
  · subst k
    have same : P768L34877S25O0.box = b := Option.some.inj (sourceP768L34877S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34877S25O0 p w inside
  · subst k
    have same : P768L34877S26O0.box = b := Option.some.inj (sourceP768L34877S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34877S26O0 p w inside
  · subst k
    have same : P768L34877S27O0.box = b := Option.some.inj (sourceP768L34877S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34877S27O0 p w inside
  · subst k
    have same : P768L34877S28O0.box = b := Option.some.inj (sourceP768L34877S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34877S28O0 p w inside
  · subst k
    have same : P768L34877S32O0.box = b := Option.some.inj (sourceP768L34877S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34877S32O0 p w inside
  · subst k
    have same : P768L34877S43O0.box = b := Option.some.inj (sourceP768L34877S43O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34877S43O0 p w inside
  · subst k
    have same : P768L34880S24O0.box = b := Option.some.inj (sourceP768L34880S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34880S24O0 p w inside
  · subst k
    have same : P768L34881S0O0.box = b := Option.some.inj (sourceP768L34881S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34881S0O0 p w inside
  · subst k
    have same : P768L34881S18O0.box = b := Option.some.inj (sourceP768L34881S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34881S18O0 p w inside
  · subst k
    have same : P768L34881S20O0.box = b := Option.some.inj (sourceP768L34881S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34881S20O0 p w inside
  · subst k
    have same : P768L34881S22O0.box = b := Option.some.inj (sourceP768L34881S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0270.rowP768L34881S22O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0270
