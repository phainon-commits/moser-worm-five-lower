import Cloud.Route.Crop.AppliedLinksPart0768Block0238
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0238
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30876,0,0),P768L30876S0O0.box),((768,30876,1,0),P768L30876S1O0.box),((768,30876,2,0),P768L30876S2O0.box),((768,30876,3,0),P768L30876S3O0.box),((768,30876,13,0),P768L30876S13O0.box),((768,30878,0,0),P768L30878S0O0.box),((768,30878,1,0),P768L30878S1O0.box),((768,30887,3,0),P768L30887S3O0.box),((768,30892,1,0),P768L30892S1O0.box),((768,30893,4,0),P768L30893S4O0.box),((768,30943,0,0),P768L30943S0O0.box),((768,30943,1,0),P768L30943S1O0.box),((768,30943,2,0),P768L30943S2O0.box),((768,30943,3,0),P768L30943S3O0.box),((768,30943,4,0),P768L30943S4O0.box),((768,30943,5,0),P768L30943S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30876S0O0 : source (768,30876,0,0) = some P768L30876S0O0.box := by decide +kernel
theorem sourceP768L30876S1O0 : source (768,30876,1,0) = some P768L30876S1O0.box := by decide +kernel
theorem sourceP768L30876S2O0 : source (768,30876,2,0) = some P768L30876S2O0.box := by decide +kernel
theorem sourceP768L30876S3O0 : source (768,30876,3,0) = some P768L30876S3O0.box := by decide +kernel
theorem sourceP768L30876S13O0 : source (768,30876,13,0) = some P768L30876S13O0.box := by decide +kernel
theorem sourceP768L30878S0O0 : source (768,30878,0,0) = some P768L30878S0O0.box := by decide +kernel
theorem sourceP768L30878S1O0 : source (768,30878,1,0) = some P768L30878S1O0.box := by decide +kernel
theorem sourceP768L30887S3O0 : source (768,30887,3,0) = some P768L30887S3O0.box := by decide +kernel
theorem sourceP768L30892S1O0 : source (768,30892,1,0) = some P768L30892S1O0.box := by decide +kernel
theorem sourceP768L30893S4O0 : source (768,30893,4,0) = some P768L30893S4O0.box := by decide +kernel
theorem sourceP768L30943S0O0 : source (768,30943,0,0) = some P768L30943S0O0.box := by decide +kernel
theorem sourceP768L30943S1O0 : source (768,30943,1,0) = some P768L30943S1O0.box := by decide +kernel
theorem sourceP768L30943S2O0 : source (768,30943,2,0) = some P768L30943S2O0.box := by decide +kernel
theorem sourceP768L30943S3O0 : source (768,30943,3,0) = some P768L30943S3O0.box := by decide +kernel
theorem sourceP768L30943S4O0 : source (768,30943,4,0) = some P768L30943S4O0.box := by decide +kernel
theorem sourceP768L30943S5O0 : source (768,30943,5,0) = some P768L30943S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30876,0,0) ∨ k = (768,30876,1,0) ∨ k = (768,30876,2,0) ∨ k = (768,30876,3,0) ∨ k = (768,30876,13,0) ∨ k = (768,30878,0,0) ∨ k = (768,30878,1,0) ∨ k = (768,30887,3,0) ∨ k = (768,30892,1,0) ∨ k = (768,30893,4,0) ∨ k = (768,30943,0,0) ∨ k = (768,30943,1,0) ∨ k = (768,30943,2,0) ∨ k = (768,30943,3,0) ∨ k = (768,30943,4,0) ∨ k = (768,30943,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30876S0O0.box = b := Option.some.inj (sourceP768L30876S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30876S0O0 p w inside
  · subst k
    have same : P768L30876S1O0.box = b := Option.some.inj (sourceP768L30876S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30876S1O0 p w inside
  · subst k
    have same : P768L30876S2O0.box = b := Option.some.inj (sourceP768L30876S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30876S2O0 p w inside
  · subst k
    have same : P768L30876S3O0.box = b := Option.some.inj (sourceP768L30876S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30876S3O0 p w inside
  · subst k
    have same : P768L30876S13O0.box = b := Option.some.inj (sourceP768L30876S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30876S13O0 p w inside
  · subst k
    have same : P768L30878S0O0.box = b := Option.some.inj (sourceP768L30878S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30878S0O0 p w inside
  · subst k
    have same : P768L30878S1O0.box = b := Option.some.inj (sourceP768L30878S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30878S1O0 p w inside
  · subst k
    have same : P768L30887S3O0.box = b := Option.some.inj (sourceP768L30887S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30887S3O0 p w inside
  · subst k
    have same : P768L30892S1O0.box = b := Option.some.inj (sourceP768L30892S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30892S1O0 p w inside
  · subst k
    have same : P768L30893S4O0.box = b := Option.some.inj (sourceP768L30893S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30893S4O0 p w inside
  · subst k
    have same : P768L30943S0O0.box = b := Option.some.inj (sourceP768L30943S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30943S0O0 p w inside
  · subst k
    have same : P768L30943S1O0.box = b := Option.some.inj (sourceP768L30943S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30943S1O0 p w inside
  · subst k
    have same : P768L30943S2O0.box = b := Option.some.inj (sourceP768L30943S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30943S2O0 p w inside
  · subst k
    have same : P768L30943S3O0.box = b := Option.some.inj (sourceP768L30943S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30943S3O0 p w inside
  · subst k
    have same : P768L30943S4O0.box = b := Option.some.inj (sourceP768L30943S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30943S4O0 p w inside
  · subst k
    have same : P768L30943S5O0.box = b := Option.some.inj (sourceP768L30943S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0238.rowP768L30943S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0238
