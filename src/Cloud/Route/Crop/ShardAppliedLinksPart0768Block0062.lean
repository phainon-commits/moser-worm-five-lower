import Cloud.Route.Crop.AppliedLinksPart0768Block0062
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0062
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26260,3,0),P768L26260S3O0.box),((768,26260,4,0),P768L26260S4O0.box),((768,26260,5,0),P768L26260S5O0.box),((768,26260,8,0),P768L26260S8O0.box),((768,26260,9,0),P768L26260S9O0.box),((768,26264,0,0),P768L26264S0O0.box),((768,26264,1,0),P768L26264S1O0.box),((768,26264,2,0),P768L26264S2O0.box),((768,26264,3,0),P768L26264S3O0.box),((768,26267,1,0),P768L26267S1O0.box),((768,26270,0,0),P768L26270S0O0.box),((768,26275,0,0),P768L26275S0O0.box),((768,26275,1,0),P768L26275S1O0.box),((768,26275,2,0),P768L26275S2O0.box),((768,26275,3,0),P768L26275S3O0.box),((768,26275,4,0),P768L26275S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26260S3O0 : source (768,26260,3,0) = some P768L26260S3O0.box := by decide +kernel
theorem sourceP768L26260S4O0 : source (768,26260,4,0) = some P768L26260S4O0.box := by decide +kernel
theorem sourceP768L26260S5O0 : source (768,26260,5,0) = some P768L26260S5O0.box := by decide +kernel
theorem sourceP768L26260S8O0 : source (768,26260,8,0) = some P768L26260S8O0.box := by decide +kernel
theorem sourceP768L26260S9O0 : source (768,26260,9,0) = some P768L26260S9O0.box := by decide +kernel
theorem sourceP768L26264S0O0 : source (768,26264,0,0) = some P768L26264S0O0.box := by decide +kernel
theorem sourceP768L26264S1O0 : source (768,26264,1,0) = some P768L26264S1O0.box := by decide +kernel
theorem sourceP768L26264S2O0 : source (768,26264,2,0) = some P768L26264S2O0.box := by decide +kernel
theorem sourceP768L26264S3O0 : source (768,26264,3,0) = some P768L26264S3O0.box := by decide +kernel
theorem sourceP768L26267S1O0 : source (768,26267,1,0) = some P768L26267S1O0.box := by decide +kernel
theorem sourceP768L26270S0O0 : source (768,26270,0,0) = some P768L26270S0O0.box := by decide +kernel
theorem sourceP768L26275S0O0 : source (768,26275,0,0) = some P768L26275S0O0.box := by decide +kernel
theorem sourceP768L26275S1O0 : source (768,26275,1,0) = some P768L26275S1O0.box := by decide +kernel
theorem sourceP768L26275S2O0 : source (768,26275,2,0) = some P768L26275S2O0.box := by decide +kernel
theorem sourceP768L26275S3O0 : source (768,26275,3,0) = some P768L26275S3O0.box := by decide +kernel
theorem sourceP768L26275S4O0 : source (768,26275,4,0) = some P768L26275S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26260,3,0) ∨ k = (768,26260,4,0) ∨ k = (768,26260,5,0) ∨ k = (768,26260,8,0) ∨ k = (768,26260,9,0) ∨ k = (768,26264,0,0) ∨ k = (768,26264,1,0) ∨ k = (768,26264,2,0) ∨ k = (768,26264,3,0) ∨ k = (768,26267,1,0) ∨ k = (768,26270,0,0) ∨ k = (768,26275,0,0) ∨ k = (768,26275,1,0) ∨ k = (768,26275,2,0) ∨ k = (768,26275,3,0) ∨ k = (768,26275,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26260S3O0.box = b := Option.some.inj (sourceP768L26260S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26260S3O0 p w inside
  · subst k
    have same : P768L26260S4O0.box = b := Option.some.inj (sourceP768L26260S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26260S4O0 p w inside
  · subst k
    have same : P768L26260S5O0.box = b := Option.some.inj (sourceP768L26260S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26260S5O0 p w inside
  · subst k
    have same : P768L26260S8O0.box = b := Option.some.inj (sourceP768L26260S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26260S8O0 p w inside
  · subst k
    have same : P768L26260S9O0.box = b := Option.some.inj (sourceP768L26260S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26260S9O0 p w inside
  · subst k
    have same : P768L26264S0O0.box = b := Option.some.inj (sourceP768L26264S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26264S0O0 p w inside
  · subst k
    have same : P768L26264S1O0.box = b := Option.some.inj (sourceP768L26264S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26264S1O0 p w inside
  · subst k
    have same : P768L26264S2O0.box = b := Option.some.inj (sourceP768L26264S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26264S2O0 p w inside
  · subst k
    have same : P768L26264S3O0.box = b := Option.some.inj (sourceP768L26264S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26264S3O0 p w inside
  · subst k
    have same : P768L26267S1O0.box = b := Option.some.inj (sourceP768L26267S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26267S1O0 p w inside
  · subst k
    have same : P768L26270S0O0.box = b := Option.some.inj (sourceP768L26270S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26270S0O0 p w inside
  · subst k
    have same : P768L26275S0O0.box = b := Option.some.inj (sourceP768L26275S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26275S0O0 p w inside
  · subst k
    have same : P768L26275S1O0.box = b := Option.some.inj (sourceP768L26275S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26275S1O0 p w inside
  · subst k
    have same : P768L26275S2O0.box = b := Option.some.inj (sourceP768L26275S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26275S2O0 p w inside
  · subst k
    have same : P768L26275S3O0.box = b := Option.some.inj (sourceP768L26275S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26275S3O0 p w inside
  · subst k
    have same : P768L26275S4O0.box = b := Option.some.inj (sourceP768L26275S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0062.rowP768L26275S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0062
