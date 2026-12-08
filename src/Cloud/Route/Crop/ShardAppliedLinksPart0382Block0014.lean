import Cloud.Route.Crop.AppliedLinksPart0382Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,8065,0,0),P382L8065S0O0.box),((382,8065,4,0),P382L8065S4O0.box),((382,8065,5,0),P382L8065S5O0.box),((382,8065,6,0),P382L8065S6O0.box),((382,8065,7,0),P382L8065S7O0.box),((382,8065,16,0),P382L8065S16O0.box),((382,8065,17,0),P382L8065S17O0.box),((382,8065,18,0),P382L8065S18O0.box),((382,8065,19,0),P382L8065S19O0.box),((382,8065,23,0),P382L8065S23O0.box),((382,8065,24,0),P382L8065S24O0.box),((382,8065,25,0),P382L8065S25O0.box),((382,8065,26,0),P382L8065S26O0.box),((382,8075,3,0),P382L8075S3O0.box),((382,8227,3,0),P382L8227S3O0.box),((382,8389,1,0),P382L8389S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L8065S0O0 : source (382,8065,0,0) = some P382L8065S0O0.box := by decide +kernel
theorem sourceP382L8065S4O0 : source (382,8065,4,0) = some P382L8065S4O0.box := by decide +kernel
theorem sourceP382L8065S5O0 : source (382,8065,5,0) = some P382L8065S5O0.box := by decide +kernel
theorem sourceP382L8065S6O0 : source (382,8065,6,0) = some P382L8065S6O0.box := by decide +kernel
theorem sourceP382L8065S7O0 : source (382,8065,7,0) = some P382L8065S7O0.box := by decide +kernel
theorem sourceP382L8065S16O0 : source (382,8065,16,0) = some P382L8065S16O0.box := by decide +kernel
theorem sourceP382L8065S17O0 : source (382,8065,17,0) = some P382L8065S17O0.box := by decide +kernel
theorem sourceP382L8065S18O0 : source (382,8065,18,0) = some P382L8065S18O0.box := by decide +kernel
theorem sourceP382L8065S19O0 : source (382,8065,19,0) = some P382L8065S19O0.box := by decide +kernel
theorem sourceP382L8065S23O0 : source (382,8065,23,0) = some P382L8065S23O0.box := by decide +kernel
theorem sourceP382L8065S24O0 : source (382,8065,24,0) = some P382L8065S24O0.box := by decide +kernel
theorem sourceP382L8065S25O0 : source (382,8065,25,0) = some P382L8065S25O0.box := by decide +kernel
theorem sourceP382L8065S26O0 : source (382,8065,26,0) = some P382L8065S26O0.box := by decide +kernel
theorem sourceP382L8075S3O0 : source (382,8075,3,0) = some P382L8075S3O0.box := by decide +kernel
theorem sourceP382L8227S3O0 : source (382,8227,3,0) = some P382L8227S3O0.box := by decide +kernel
theorem sourceP382L8389S1O0 : source (382,8389,1,0) = some P382L8389S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,8065,0,0) ∨ k = (382,8065,4,0) ∨ k = (382,8065,5,0) ∨ k = (382,8065,6,0) ∨ k = (382,8065,7,0) ∨ k = (382,8065,16,0) ∨ k = (382,8065,17,0) ∨ k = (382,8065,18,0) ∨ k = (382,8065,19,0) ∨ k = (382,8065,23,0) ∨ k = (382,8065,24,0) ∨ k = (382,8065,25,0) ∨ k = (382,8065,26,0) ∨ k = (382,8075,3,0) ∨ k = (382,8227,3,0) ∨ k = (382,8389,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L8065S0O0.box = b := Option.some.inj (sourceP382L8065S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S0O0 p w inside
  · subst k
    have same : P382L8065S4O0.box = b := Option.some.inj (sourceP382L8065S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S4O0 p w inside
  · subst k
    have same : P382L8065S5O0.box = b := Option.some.inj (sourceP382L8065S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S5O0 p w inside
  · subst k
    have same : P382L8065S6O0.box = b := Option.some.inj (sourceP382L8065S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S6O0 p w inside
  · subst k
    have same : P382L8065S7O0.box = b := Option.some.inj (sourceP382L8065S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S7O0 p w inside
  · subst k
    have same : P382L8065S16O0.box = b := Option.some.inj (sourceP382L8065S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S16O0 p w inside
  · subst k
    have same : P382L8065S17O0.box = b := Option.some.inj (sourceP382L8065S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S17O0 p w inside
  · subst k
    have same : P382L8065S18O0.box = b := Option.some.inj (sourceP382L8065S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S18O0 p w inside
  · subst k
    have same : P382L8065S19O0.box = b := Option.some.inj (sourceP382L8065S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S19O0 p w inside
  · subst k
    have same : P382L8065S23O0.box = b := Option.some.inj (sourceP382L8065S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S23O0 p w inside
  · subst k
    have same : P382L8065S24O0.box = b := Option.some.inj (sourceP382L8065S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S24O0 p w inside
  · subst k
    have same : P382L8065S25O0.box = b := Option.some.inj (sourceP382L8065S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S25O0 p w inside
  · subst k
    have same : P382L8065S26O0.box = b := Option.some.inj (sourceP382L8065S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8065S26O0 p w inside
  · subst k
    have same : P382L8075S3O0.box = b := Option.some.inj (sourceP382L8075S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8075S3O0 p w inside
  · subst k
    have same : P382L8227S3O0.box = b := Option.some.inj (sourceP382L8227S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8227S3O0 p w inside
  · subst k
    have same : P382L8389S1O0.box = b := Option.some.inj (sourceP382L8389S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0014.rowP382L8389S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0014
