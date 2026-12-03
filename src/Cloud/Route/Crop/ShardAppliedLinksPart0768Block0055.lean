import Cloud.Route.Crop.AppliedLinksPart0768Block0055
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0055
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,25421,8,0),P768L25421S8O0.box),((768,25421,10,0),P768L25421S10O0.box),((768,25421,13,0),P768L25421S13O0.box),((768,25421,14,0),P768L25421S14O0.box),((768,25421,15,0),P768L25421S15O0.box),((768,25495,5,0),P768L25495S5O0.box),((768,25534,3,0),P768L25534S3O0.box),((768,25970,0,0),P768L25970S0O0.box),((768,26158,0,0),P768L26158S0O0.box),((768,26158,5,0),P768L26158S5O0.box),((768,26158,6,0),P768L26158S6O0.box),((768,26161,1,0),P768L26161S1O0.box),((768,26161,2,0),P768L26161S2O0.box),((768,26161,3,0),P768L26161S3O0.box),((768,26161,4,0),P768L26161S4O0.box),((768,26161,5,0),P768L26161S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L25421S8O0 : source (768,25421,8,0) = some P768L25421S8O0.box := by decide +kernel
theorem sourceP768L25421S10O0 : source (768,25421,10,0) = some P768L25421S10O0.box := by decide +kernel
theorem sourceP768L25421S13O0 : source (768,25421,13,0) = some P768L25421S13O0.box := by decide +kernel
theorem sourceP768L25421S14O0 : source (768,25421,14,0) = some P768L25421S14O0.box := by decide +kernel
theorem sourceP768L25421S15O0 : source (768,25421,15,0) = some P768L25421S15O0.box := by decide +kernel
theorem sourceP768L25495S5O0 : source (768,25495,5,0) = some P768L25495S5O0.box := by decide +kernel
theorem sourceP768L25534S3O0 : source (768,25534,3,0) = some P768L25534S3O0.box := by decide +kernel
theorem sourceP768L25970S0O0 : source (768,25970,0,0) = some P768L25970S0O0.box := by decide +kernel
theorem sourceP768L26158S0O0 : source (768,26158,0,0) = some P768L26158S0O0.box := by decide +kernel
theorem sourceP768L26158S5O0 : source (768,26158,5,0) = some P768L26158S5O0.box := by decide +kernel
theorem sourceP768L26158S6O0 : source (768,26158,6,0) = some P768L26158S6O0.box := by decide +kernel
theorem sourceP768L26161S1O0 : source (768,26161,1,0) = some P768L26161S1O0.box := by decide +kernel
theorem sourceP768L26161S2O0 : source (768,26161,2,0) = some P768L26161S2O0.box := by decide +kernel
theorem sourceP768L26161S3O0 : source (768,26161,3,0) = some P768L26161S3O0.box := by decide +kernel
theorem sourceP768L26161S4O0 : source (768,26161,4,0) = some P768L26161S4O0.box := by decide +kernel
theorem sourceP768L26161S5O0 : source (768,26161,5,0) = some P768L26161S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,25421,8,0) ∨ k = (768,25421,10,0) ∨ k = (768,25421,13,0) ∨ k = (768,25421,14,0) ∨ k = (768,25421,15,0) ∨ k = (768,25495,5,0) ∨ k = (768,25534,3,0) ∨ k = (768,25970,0,0) ∨ k = (768,26158,0,0) ∨ k = (768,26158,5,0) ∨ k = (768,26158,6,0) ∨ k = (768,26161,1,0) ∨ k = (768,26161,2,0) ∨ k = (768,26161,3,0) ∨ k = (768,26161,4,0) ∨ k = (768,26161,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L25421S8O0.box = b := Option.some.inj (sourceP768L25421S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L25421S8O0 p w inside
  · subst k
    have same : P768L25421S10O0.box = b := Option.some.inj (sourceP768L25421S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L25421S10O0 p w inside
  · subst k
    have same : P768L25421S13O0.box = b := Option.some.inj (sourceP768L25421S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L25421S13O0 p w inside
  · subst k
    have same : P768L25421S14O0.box = b := Option.some.inj (sourceP768L25421S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L25421S14O0 p w inside
  · subst k
    have same : P768L25421S15O0.box = b := Option.some.inj (sourceP768L25421S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L25421S15O0 p w inside
  · subst k
    have same : P768L25495S5O0.box = b := Option.some.inj (sourceP768L25495S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L25495S5O0 p w inside
  · subst k
    have same : P768L25534S3O0.box = b := Option.some.inj (sourceP768L25534S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L25534S3O0 p w inside
  · subst k
    have same : P768L25970S0O0.box = b := Option.some.inj (sourceP768L25970S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L25970S0O0 p w inside
  · subst k
    have same : P768L26158S0O0.box = b := Option.some.inj (sourceP768L26158S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L26158S0O0 p w inside
  · subst k
    have same : P768L26158S5O0.box = b := Option.some.inj (sourceP768L26158S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L26158S5O0 p w inside
  · subst k
    have same : P768L26158S6O0.box = b := Option.some.inj (sourceP768L26158S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L26158S6O0 p w inside
  · subst k
    have same : P768L26161S1O0.box = b := Option.some.inj (sourceP768L26161S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L26161S1O0 p w inside
  · subst k
    have same : P768L26161S2O0.box = b := Option.some.inj (sourceP768L26161S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L26161S2O0 p w inside
  · subst k
    have same : P768L26161S3O0.box = b := Option.some.inj (sourceP768L26161S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L26161S3O0 p w inside
  · subst k
    have same : P768L26161S4O0.box = b := Option.some.inj (sourceP768L26161S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L26161S4O0 p w inside
  · subst k
    have same : P768L26161S5O0.box = b := Option.some.inj (sourceP768L26161S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0055.rowP768L26161S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0055
