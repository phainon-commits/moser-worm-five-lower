import Cloud.Route.Crop.AppliedLinksPart0768Block0296
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0296
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,36542,0,0),P768L36542S0O0.box),((768,36609,6,0),P768L36609S6O0.box),((768,36609,8,0),P768L36609S8O0.box),((768,36612,3,0),P768L36612S3O0.box),((768,36612,5,0),P768L36612S5O0.box),((768,36642,1,0),P768L36642S1O0.box),((768,36642,2,0),P768L36642S2O0.box),((768,36659,5,0),P768L36659S5O0.box),((768,36659,6,0),P768L36659S6O0.box),((768,36659,9,0),P768L36659S9O0.box),((768,36659,11,0),P768L36659S11O0.box),((768,36662,5,0),P768L36662S5O0.box),((768,36662,7,0),P768L36662S7O0.box),((768,36671,1,0),P768L36671S1O0.box),((768,36735,3,0),P768L36735S3O0.box),((768,36735,4,0),P768L36735S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L36542S0O0 : source (768,36542,0,0) = some P768L36542S0O0.box := by decide +kernel
theorem sourceP768L36609S6O0 : source (768,36609,6,0) = some P768L36609S6O0.box := by decide +kernel
theorem sourceP768L36609S8O0 : source (768,36609,8,0) = some P768L36609S8O0.box := by decide +kernel
theorem sourceP768L36612S3O0 : source (768,36612,3,0) = some P768L36612S3O0.box := by decide +kernel
theorem sourceP768L36612S5O0 : source (768,36612,5,0) = some P768L36612S5O0.box := by decide +kernel
theorem sourceP768L36642S1O0 : source (768,36642,1,0) = some P768L36642S1O0.box := by decide +kernel
theorem sourceP768L36642S2O0 : source (768,36642,2,0) = some P768L36642S2O0.box := by decide +kernel
theorem sourceP768L36659S5O0 : source (768,36659,5,0) = some P768L36659S5O0.box := by decide +kernel
theorem sourceP768L36659S6O0 : source (768,36659,6,0) = some P768L36659S6O0.box := by decide +kernel
theorem sourceP768L36659S9O0 : source (768,36659,9,0) = some P768L36659S9O0.box := by decide +kernel
theorem sourceP768L36659S11O0 : source (768,36659,11,0) = some P768L36659S11O0.box := by decide +kernel
theorem sourceP768L36662S5O0 : source (768,36662,5,0) = some P768L36662S5O0.box := by decide +kernel
theorem sourceP768L36662S7O0 : source (768,36662,7,0) = some P768L36662S7O0.box := by decide +kernel
theorem sourceP768L36671S1O0 : source (768,36671,1,0) = some P768L36671S1O0.box := by decide +kernel
theorem sourceP768L36735S3O0 : source (768,36735,3,0) = some P768L36735S3O0.box := by decide +kernel
theorem sourceP768L36735S4O0 : source (768,36735,4,0) = some P768L36735S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,36542,0,0) ∨ k = (768,36609,6,0) ∨ k = (768,36609,8,0) ∨ k = (768,36612,3,0) ∨ k = (768,36612,5,0) ∨ k = (768,36642,1,0) ∨ k = (768,36642,2,0) ∨ k = (768,36659,5,0) ∨ k = (768,36659,6,0) ∨ k = (768,36659,9,0) ∨ k = (768,36659,11,0) ∨ k = (768,36662,5,0) ∨ k = (768,36662,7,0) ∨ k = (768,36671,1,0) ∨ k = (768,36735,3,0) ∨ k = (768,36735,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L36542S0O0.box = b := Option.some.inj (sourceP768L36542S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36542S0O0 p w inside
  · subst k
    have same : P768L36609S6O0.box = b := Option.some.inj (sourceP768L36609S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36609S6O0 p w inside
  · subst k
    have same : P768L36609S8O0.box = b := Option.some.inj (sourceP768L36609S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36609S8O0 p w inside
  · subst k
    have same : P768L36612S3O0.box = b := Option.some.inj (sourceP768L36612S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36612S3O0 p w inside
  · subst k
    have same : P768L36612S5O0.box = b := Option.some.inj (sourceP768L36612S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36612S5O0 p w inside
  · subst k
    have same : P768L36642S1O0.box = b := Option.some.inj (sourceP768L36642S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36642S1O0 p w inside
  · subst k
    have same : P768L36642S2O0.box = b := Option.some.inj (sourceP768L36642S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36642S2O0 p w inside
  · subst k
    have same : P768L36659S5O0.box = b := Option.some.inj (sourceP768L36659S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36659S5O0 p w inside
  · subst k
    have same : P768L36659S6O0.box = b := Option.some.inj (sourceP768L36659S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36659S6O0 p w inside
  · subst k
    have same : P768L36659S9O0.box = b := Option.some.inj (sourceP768L36659S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36659S9O0 p w inside
  · subst k
    have same : P768L36659S11O0.box = b := Option.some.inj (sourceP768L36659S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36659S11O0 p w inside
  · subst k
    have same : P768L36662S5O0.box = b := Option.some.inj (sourceP768L36662S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36662S5O0 p w inside
  · subst k
    have same : P768L36662S7O0.box = b := Option.some.inj (sourceP768L36662S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36662S7O0 p w inside
  · subst k
    have same : P768L36671S1O0.box = b := Option.some.inj (sourceP768L36671S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36671S1O0 p w inside
  · subst k
    have same : P768L36735S3O0.box = b := Option.some.inj (sourceP768L36735S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36735S3O0 p w inside
  · subst k
    have same : P768L36735S4O0.box = b := Option.some.inj (sourceP768L36735S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0296.rowP768L36735S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0296
