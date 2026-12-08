import Cloud.Route.Crop.AppliedLinksPart0768Block0246
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0246
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34238,7,0),P768L34238S7O0.box),((768,34238,8,0),P768L34238S8O0.box),((768,34317,1,0),P768L34317S1O0.box),((768,34322,1,0),P768L34322S1O0.box),((768,34322,2,0),P768L34322S2O0.box),((768,34322,5,0),P768L34322S5O0.box),((768,34322,11,0),P768L34322S11O0.box),((768,34322,14,0),P768L34322S14O0.box),((768,34322,22,0),P768L34322S22O0.box),((768,34322,23,0),P768L34322S23O0.box),((768,34326,7,0),P768L34326S7O0.box),((768,34328,0,0),P768L34328S0O0.box),((768,34328,2,0),P768L34328S2O0.box),((768,34328,3,0),P768L34328S3O0.box),((768,34328,5,0),P768L34328S5O0.box),((768,34328,8,0),P768L34328S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34238S7O0 : source (768,34238,7,0) = some P768L34238S7O0.box := by decide +kernel
theorem sourceP768L34238S8O0 : source (768,34238,8,0) = some P768L34238S8O0.box := by decide +kernel
theorem sourceP768L34317S1O0 : source (768,34317,1,0) = some P768L34317S1O0.box := by decide +kernel
theorem sourceP768L34322S1O0 : source (768,34322,1,0) = some P768L34322S1O0.box := by decide +kernel
theorem sourceP768L34322S2O0 : source (768,34322,2,0) = some P768L34322S2O0.box := by decide +kernel
theorem sourceP768L34322S5O0 : source (768,34322,5,0) = some P768L34322S5O0.box := by decide +kernel
theorem sourceP768L34322S11O0 : source (768,34322,11,0) = some P768L34322S11O0.box := by decide +kernel
theorem sourceP768L34322S14O0 : source (768,34322,14,0) = some P768L34322S14O0.box := by decide +kernel
theorem sourceP768L34322S22O0 : source (768,34322,22,0) = some P768L34322S22O0.box := by decide +kernel
theorem sourceP768L34322S23O0 : source (768,34322,23,0) = some P768L34322S23O0.box := by decide +kernel
theorem sourceP768L34326S7O0 : source (768,34326,7,0) = some P768L34326S7O0.box := by decide +kernel
theorem sourceP768L34328S0O0 : source (768,34328,0,0) = some P768L34328S0O0.box := by decide +kernel
theorem sourceP768L34328S2O0 : source (768,34328,2,0) = some P768L34328S2O0.box := by decide +kernel
theorem sourceP768L34328S3O0 : source (768,34328,3,0) = some P768L34328S3O0.box := by decide +kernel
theorem sourceP768L34328S5O0 : source (768,34328,5,0) = some P768L34328S5O0.box := by decide +kernel
theorem sourceP768L34328S8O0 : source (768,34328,8,0) = some P768L34328S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34238,7,0) ∨ k = (768,34238,8,0) ∨ k = (768,34317,1,0) ∨ k = (768,34322,1,0) ∨ k = (768,34322,2,0) ∨ k = (768,34322,5,0) ∨ k = (768,34322,11,0) ∨ k = (768,34322,14,0) ∨ k = (768,34322,22,0) ∨ k = (768,34322,23,0) ∨ k = (768,34326,7,0) ∨ k = (768,34328,0,0) ∨ k = (768,34328,2,0) ∨ k = (768,34328,3,0) ∨ k = (768,34328,5,0) ∨ k = (768,34328,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34238S7O0.box = b := Option.some.inj (sourceP768L34238S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34238S7O0 p w inside
  · subst k
    have same : P768L34238S8O0.box = b := Option.some.inj (sourceP768L34238S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34238S8O0 p w inside
  · subst k
    have same : P768L34317S1O0.box = b := Option.some.inj (sourceP768L34317S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34317S1O0 p w inside
  · subst k
    have same : P768L34322S1O0.box = b := Option.some.inj (sourceP768L34322S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34322S1O0 p w inside
  · subst k
    have same : P768L34322S2O0.box = b := Option.some.inj (sourceP768L34322S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34322S2O0 p w inside
  · subst k
    have same : P768L34322S5O0.box = b := Option.some.inj (sourceP768L34322S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34322S5O0 p w inside
  · subst k
    have same : P768L34322S11O0.box = b := Option.some.inj (sourceP768L34322S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34322S11O0 p w inside
  · subst k
    have same : P768L34322S14O0.box = b := Option.some.inj (sourceP768L34322S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34322S14O0 p w inside
  · subst k
    have same : P768L34322S22O0.box = b := Option.some.inj (sourceP768L34322S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34322S22O0 p w inside
  · subst k
    have same : P768L34322S23O0.box = b := Option.some.inj (sourceP768L34322S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34322S23O0 p w inside
  · subst k
    have same : P768L34326S7O0.box = b := Option.some.inj (sourceP768L34326S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34326S7O0 p w inside
  · subst k
    have same : P768L34328S0O0.box = b := Option.some.inj (sourceP768L34328S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34328S0O0 p w inside
  · subst k
    have same : P768L34328S2O0.box = b := Option.some.inj (sourceP768L34328S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34328S2O0 p w inside
  · subst k
    have same : P768L34328S3O0.box = b := Option.some.inj (sourceP768L34328S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34328S3O0 p w inside
  · subst k
    have same : P768L34328S5O0.box = b := Option.some.inj (sourceP768L34328S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34328S5O0 p w inside
  · subst k
    have same : P768L34328S8O0.box = b := Option.some.inj (sourceP768L34328S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0246.rowP768L34328S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0246
