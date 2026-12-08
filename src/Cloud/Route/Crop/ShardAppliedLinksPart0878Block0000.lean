import Cloud.Route.Crop.AppliedLinksPart0878Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0878Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((878,224,0,0),P878L224S0O0.box),((878,224,1,0),P878L224S1O0.box),((878,224,2,0),P878L224S2O0.box),((878,224,3,0),P878L224S3O0.box),((878,224,4,0),P878L224S4O0.box),((878,224,5,0),P878L224S5O0.box),((878,345,0,0),P878L345S0O0.box),((878,345,1,0),P878L345S1O0.box),((878,345,2,0),P878L345S2O0.box),((878,345,3,0),P878L345S3O0.box),((878,413,0,0),P878L413S0O0.box),((878,413,1,0),P878L413S1O0.box),((878,413,2,0),P878L413S2O0.box),((878,413,3,0),P878L413S3O0.box),((878,413,4,0),P878L413S4O0.box),((878,418,0,0),P878L418S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP878L224S0O0 : source (878,224,0,0) = some P878L224S0O0.box := by decide +kernel
theorem sourceP878L224S1O0 : source (878,224,1,0) = some P878L224S1O0.box := by decide +kernel
theorem sourceP878L224S2O0 : source (878,224,2,0) = some P878L224S2O0.box := by decide +kernel
theorem sourceP878L224S3O0 : source (878,224,3,0) = some P878L224S3O0.box := by decide +kernel
theorem sourceP878L224S4O0 : source (878,224,4,0) = some P878L224S4O0.box := by decide +kernel
theorem sourceP878L224S5O0 : source (878,224,5,0) = some P878L224S5O0.box := by decide +kernel
theorem sourceP878L345S0O0 : source (878,345,0,0) = some P878L345S0O0.box := by decide +kernel
theorem sourceP878L345S1O0 : source (878,345,1,0) = some P878L345S1O0.box := by decide +kernel
theorem sourceP878L345S2O0 : source (878,345,2,0) = some P878L345S2O0.box := by decide +kernel
theorem sourceP878L345S3O0 : source (878,345,3,0) = some P878L345S3O0.box := by decide +kernel
theorem sourceP878L413S0O0 : source (878,413,0,0) = some P878L413S0O0.box := by decide +kernel
theorem sourceP878L413S1O0 : source (878,413,1,0) = some P878L413S1O0.box := by decide +kernel
theorem sourceP878L413S2O0 : source (878,413,2,0) = some P878L413S2O0.box := by decide +kernel
theorem sourceP878L413S3O0 : source (878,413,3,0) = some P878L413S3O0.box := by decide +kernel
theorem sourceP878L413S4O0 : source (878,413,4,0) = some P878L413S4O0.box := by decide +kernel
theorem sourceP878L418S0O0 : source (878,418,0,0) = some P878L418S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (878,224,0,0) ∨ k = (878,224,1,0) ∨ k = (878,224,2,0) ∨ k = (878,224,3,0) ∨ k = (878,224,4,0) ∨ k = (878,224,5,0) ∨ k = (878,345,0,0) ∨ k = (878,345,1,0) ∨ k = (878,345,2,0) ∨ k = (878,345,3,0) ∨ k = (878,413,0,0) ∨ k = (878,413,1,0) ∨ k = (878,413,2,0) ∨ k = (878,413,3,0) ∨ k = (878,413,4,0) ∨ k = (878,418,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0878.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P878L224S0O0.box = b := Option.some.inj (sourceP878L224S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L224S0O0 p w inside
  · subst k
    have same : P878L224S1O0.box = b := Option.some.inj (sourceP878L224S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L224S1O0 p w inside
  · subst k
    have same : P878L224S2O0.box = b := Option.some.inj (sourceP878L224S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L224S2O0 p w inside
  · subst k
    have same : P878L224S3O0.box = b := Option.some.inj (sourceP878L224S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L224S3O0 p w inside
  · subst k
    have same : P878L224S4O0.box = b := Option.some.inj (sourceP878L224S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L224S4O0 p w inside
  · subst k
    have same : P878L224S5O0.box = b := Option.some.inj (sourceP878L224S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L224S5O0 p w inside
  · subst k
    have same : P878L345S0O0.box = b := Option.some.inj (sourceP878L345S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L345S0O0 p w inside
  · subst k
    have same : P878L345S1O0.box = b := Option.some.inj (sourceP878L345S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L345S1O0 p w inside
  · subst k
    have same : P878L345S2O0.box = b := Option.some.inj (sourceP878L345S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L345S2O0 p w inside
  · subst k
    have same : P878L345S3O0.box = b := Option.some.inj (sourceP878L345S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L345S3O0 p w inside
  · subst k
    have same : P878L413S0O0.box = b := Option.some.inj (sourceP878L413S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L413S0O0 p w inside
  · subst k
    have same : P878L413S1O0.box = b := Option.some.inj (sourceP878L413S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L413S1O0 p w inside
  · subst k
    have same : P878L413S2O0.box = b := Option.some.inj (sourceP878L413S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L413S2O0 p w inside
  · subst k
    have same : P878L413S3O0.box = b := Option.some.inj (sourceP878L413S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L413S3O0 p w inside
  · subst k
    have same : P878L413S4O0.box = b := Option.some.inj (sourceP878L413S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L413S4O0 p w inside
  · subst k
    have same : P878L418S0O0.box = b := Option.some.inj (sourceP878L418S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0000.rowP878L418S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0878Block0000
