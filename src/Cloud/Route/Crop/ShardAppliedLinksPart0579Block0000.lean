import Cloud.Route.Crop.AppliedLinksPart0579Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0579Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((579,184,0,0),P579L184S0O0.box),((579,184,2,0),P579L184S2O0.box),((579,209,0,0),P579L209S0O0.box),((579,209,2,0),P579L209S2O0.box),((579,226,1,0),P579L226S1O0.box),((579,226,2,0),P579L226S2O0.box),((579,242,2,0),P579L242S2O0.box),((579,242,3,0),P579L242S3O0.box),((579,245,2,0),P579L245S2O0.box),((579,245,4,0),P579L245S4O0.box),((579,249,2,0),P579L249S2O0.box),((579,249,3,0),P579L249S3O0.box),((579,253,2,0),P579L253S2O0.box),((579,253,3,0),P579L253S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP579L184S0O0 : source (579,184,0,0) = some P579L184S0O0.box := by decide +kernel
theorem sourceP579L184S2O0 : source (579,184,2,0) = some P579L184S2O0.box := by decide +kernel
theorem sourceP579L209S0O0 : source (579,209,0,0) = some P579L209S0O0.box := by decide +kernel
theorem sourceP579L209S2O0 : source (579,209,2,0) = some P579L209S2O0.box := by decide +kernel
theorem sourceP579L226S1O0 : source (579,226,1,0) = some P579L226S1O0.box := by decide +kernel
theorem sourceP579L226S2O0 : source (579,226,2,0) = some P579L226S2O0.box := by decide +kernel
theorem sourceP579L242S2O0 : source (579,242,2,0) = some P579L242S2O0.box := by decide +kernel
theorem sourceP579L242S3O0 : source (579,242,3,0) = some P579L242S3O0.box := by decide +kernel
theorem sourceP579L245S2O0 : source (579,245,2,0) = some P579L245S2O0.box := by decide +kernel
theorem sourceP579L245S4O0 : source (579,245,4,0) = some P579L245S4O0.box := by decide +kernel
theorem sourceP579L249S2O0 : source (579,249,2,0) = some P579L249S2O0.box := by decide +kernel
theorem sourceP579L249S3O0 : source (579,249,3,0) = some P579L249S3O0.box := by decide +kernel
theorem sourceP579L253S2O0 : source (579,253,2,0) = some P579L253S2O0.box := by decide +kernel
theorem sourceP579L253S3O0 : source (579,253,3,0) = some P579L253S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (579,184,0,0) ∨ k = (579,184,2,0) ∨ k = (579,209,0,0) ∨ k = (579,209,2,0) ∨ k = (579,226,1,0) ∨ k = (579,226,2,0) ∨ k = (579,242,2,0) ∨ k = (579,242,3,0) ∨ k = (579,245,2,0) ∨ k = (579,245,4,0) ∨ k = (579,249,2,0) ∨ k = (579,249,3,0) ∨ k = (579,253,2,0) ∨ k = (579,253,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0579.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · subst k
    have same : P579L184S0O0.box = b := Option.some.inj (sourceP579L184S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L184S0O0 p w inside
  · subst k
    have same : P579L184S2O0.box = b := Option.some.inj (sourceP579L184S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L184S2O0 p w inside
  · subst k
    have same : P579L209S0O0.box = b := Option.some.inj (sourceP579L209S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L209S0O0 p w inside
  · subst k
    have same : P579L209S2O0.box = b := Option.some.inj (sourceP579L209S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L209S2O0 p w inside
  · subst k
    have same : P579L226S1O0.box = b := Option.some.inj (sourceP579L226S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L226S1O0 p w inside
  · subst k
    have same : P579L226S2O0.box = b := Option.some.inj (sourceP579L226S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L226S2O0 p w inside
  · subst k
    have same : P579L242S2O0.box = b := Option.some.inj (sourceP579L242S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L242S2O0 p w inside
  · subst k
    have same : P579L242S3O0.box = b := Option.some.inj (sourceP579L242S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L242S3O0 p w inside
  · subst k
    have same : P579L245S2O0.box = b := Option.some.inj (sourceP579L245S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L245S2O0 p w inside
  · subst k
    have same : P579L245S4O0.box = b := Option.some.inj (sourceP579L245S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L245S4O0 p w inside
  · subst k
    have same : P579L249S2O0.box = b := Option.some.inj (sourceP579L249S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L249S2O0 p w inside
  · subst k
    have same : P579L249S3O0.box = b := Option.some.inj (sourceP579L249S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L249S3O0 p w inside
  · subst k
    have same : P579L253S2O0.box = b := Option.some.inj (sourceP579L253S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L253S2O0 p w inside
  · subst k
    have same : P579L253S3O0.box = b := Option.some.inj (sourceP579L253S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0579Block0000.rowP579L253S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0579Block0000
