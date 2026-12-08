import Cloud.Route.Crop.AppliedLinksPart0382Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,10612,11,0),P382L10612S11O0.box),((382,10626,3,0),P382L10626S3O0.box),((382,10626,4,0),P382L10626S4O0.box),((382,10627,3,0),P382L10627S3O0.box),((382,10627,5,0),P382L10627S5O0.box),((382,10627,7,0),P382L10627S7O0.box),((382,10627,9,0),P382L10627S9O0.box),((382,10637,0,0),P382L10637S0O0.box),((382,10653,0,0),P382L10653S0O0.box),((382,10653,1,0),P382L10653S1O0.box),((382,10653,2,0),P382L10653S2O0.box),((382,10663,0,0),P382L10663S0O0.box),((382,10663,1,0),P382L10663S1O0.box),((382,10663,2,0),P382L10663S2O0.box),((382,10685,2,0),P382L10685S2O0.box),((382,10685,4,0),P382L10685S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L10612S11O0 : source (382,10612,11,0) = some P382L10612S11O0.box := by decide +kernel
theorem sourceP382L10626S3O0 : source (382,10626,3,0) = some P382L10626S3O0.box := by decide +kernel
theorem sourceP382L10626S4O0 : source (382,10626,4,0) = some P382L10626S4O0.box := by decide +kernel
theorem sourceP382L10627S3O0 : source (382,10627,3,0) = some P382L10627S3O0.box := by decide +kernel
theorem sourceP382L10627S5O0 : source (382,10627,5,0) = some P382L10627S5O0.box := by decide +kernel
theorem sourceP382L10627S7O0 : source (382,10627,7,0) = some P382L10627S7O0.box := by decide +kernel
theorem sourceP382L10627S9O0 : source (382,10627,9,0) = some P382L10627S9O0.box := by decide +kernel
theorem sourceP382L10637S0O0 : source (382,10637,0,0) = some P382L10637S0O0.box := by decide +kernel
theorem sourceP382L10653S0O0 : source (382,10653,0,0) = some P382L10653S0O0.box := by decide +kernel
theorem sourceP382L10653S1O0 : source (382,10653,1,0) = some P382L10653S1O0.box := by decide +kernel
theorem sourceP382L10653S2O0 : source (382,10653,2,0) = some P382L10653S2O0.box := by decide +kernel
theorem sourceP382L10663S0O0 : source (382,10663,0,0) = some P382L10663S0O0.box := by decide +kernel
theorem sourceP382L10663S1O0 : source (382,10663,1,0) = some P382L10663S1O0.box := by decide +kernel
theorem sourceP382L10663S2O0 : source (382,10663,2,0) = some P382L10663S2O0.box := by decide +kernel
theorem sourceP382L10685S2O0 : source (382,10685,2,0) = some P382L10685S2O0.box := by decide +kernel
theorem sourceP382L10685S4O0 : source (382,10685,4,0) = some P382L10685S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,10612,11,0) ∨ k = (382,10626,3,0) ∨ k = (382,10626,4,0) ∨ k = (382,10627,3,0) ∨ k = (382,10627,5,0) ∨ k = (382,10627,7,0) ∨ k = (382,10627,9,0) ∨ k = (382,10637,0,0) ∨ k = (382,10653,0,0) ∨ k = (382,10653,1,0) ∨ k = (382,10653,2,0) ∨ k = (382,10663,0,0) ∨ k = (382,10663,1,0) ∨ k = (382,10663,2,0) ∨ k = (382,10685,2,0) ∨ k = (382,10685,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L10612S11O0.box = b := Option.some.inj (sourceP382L10612S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10612S11O0 p w inside
  · subst k
    have same : P382L10626S3O0.box = b := Option.some.inj (sourceP382L10626S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10626S3O0 p w inside
  · subst k
    have same : P382L10626S4O0.box = b := Option.some.inj (sourceP382L10626S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10626S4O0 p w inside
  · subst k
    have same : P382L10627S3O0.box = b := Option.some.inj (sourceP382L10627S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10627S3O0 p w inside
  · subst k
    have same : P382L10627S5O0.box = b := Option.some.inj (sourceP382L10627S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10627S5O0 p w inside
  · subst k
    have same : P382L10627S7O0.box = b := Option.some.inj (sourceP382L10627S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10627S7O0 p w inside
  · subst k
    have same : P382L10627S9O0.box = b := Option.some.inj (sourceP382L10627S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10627S9O0 p w inside
  · subst k
    have same : P382L10637S0O0.box = b := Option.some.inj (sourceP382L10637S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10637S0O0 p w inside
  · subst k
    have same : P382L10653S0O0.box = b := Option.some.inj (sourceP382L10653S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10653S0O0 p w inside
  · subst k
    have same : P382L10653S1O0.box = b := Option.some.inj (sourceP382L10653S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10653S1O0 p w inside
  · subst k
    have same : P382L10653S2O0.box = b := Option.some.inj (sourceP382L10653S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10653S2O0 p w inside
  · subst k
    have same : P382L10663S0O0.box = b := Option.some.inj (sourceP382L10663S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10663S0O0 p w inside
  · subst k
    have same : P382L10663S1O0.box = b := Option.some.inj (sourceP382L10663S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10663S1O0 p w inside
  · subst k
    have same : P382L10663S2O0.box = b := Option.some.inj (sourceP382L10663S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10663S2O0 p w inside
  · subst k
    have same : P382L10685S2O0.box = b := Option.some.inj (sourceP382L10685S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10685S2O0 p w inside
  · subst k
    have same : P382L10685S4O0.box = b := Option.some.inj (sourceP382L10685S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0021.rowP382L10685S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0021
