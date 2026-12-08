import Cloud.Route.Crop.AppliedLinksPart0768Block0140
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0140
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27613,1,0),P768L27613S1O0.box),((768,27613,3,0),P768L27613S3O0.box),((768,27613,4,0),P768L27613S4O0.box),((768,27613,5,0),P768L27613S5O0.box),((768,27613,6,0),P768L27613S6O0.box),((768,27619,1,0),P768L27619S1O0.box),((768,27619,5,0),P768L27619S5O0.box),((768,27620,1,0),P768L27620S1O0.box),((768,27620,3,0),P768L27620S3O0.box),((768,27620,4,0),P768L27620S4O0.box),((768,27620,5,0),P768L27620S5O0.box),((768,27620,6,0),P768L27620S6O0.box),((768,27624,1,0),P768L27624S1O0.box),((768,27624,3,0),P768L27624S3O0.box),((768,27624,4,0),P768L27624S4O0.box),((768,27624,5,0),P768L27624S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27613S1O0 : source (768,27613,1,0) = some P768L27613S1O0.box := by decide +kernel
theorem sourceP768L27613S3O0 : source (768,27613,3,0) = some P768L27613S3O0.box := by decide +kernel
theorem sourceP768L27613S4O0 : source (768,27613,4,0) = some P768L27613S4O0.box := by decide +kernel
theorem sourceP768L27613S5O0 : source (768,27613,5,0) = some P768L27613S5O0.box := by decide +kernel
theorem sourceP768L27613S6O0 : source (768,27613,6,0) = some P768L27613S6O0.box := by decide +kernel
theorem sourceP768L27619S1O0 : source (768,27619,1,0) = some P768L27619S1O0.box := by decide +kernel
theorem sourceP768L27619S5O0 : source (768,27619,5,0) = some P768L27619S5O0.box := by decide +kernel
theorem sourceP768L27620S1O0 : source (768,27620,1,0) = some P768L27620S1O0.box := by decide +kernel
theorem sourceP768L27620S3O0 : source (768,27620,3,0) = some P768L27620S3O0.box := by decide +kernel
theorem sourceP768L27620S4O0 : source (768,27620,4,0) = some P768L27620S4O0.box := by decide +kernel
theorem sourceP768L27620S5O0 : source (768,27620,5,0) = some P768L27620S5O0.box := by decide +kernel
theorem sourceP768L27620S6O0 : source (768,27620,6,0) = some P768L27620S6O0.box := by decide +kernel
theorem sourceP768L27624S1O0 : source (768,27624,1,0) = some P768L27624S1O0.box := by decide +kernel
theorem sourceP768L27624S3O0 : source (768,27624,3,0) = some P768L27624S3O0.box := by decide +kernel
theorem sourceP768L27624S4O0 : source (768,27624,4,0) = some P768L27624S4O0.box := by decide +kernel
theorem sourceP768L27624S5O0 : source (768,27624,5,0) = some P768L27624S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27613,1,0) ∨ k = (768,27613,3,0) ∨ k = (768,27613,4,0) ∨ k = (768,27613,5,0) ∨ k = (768,27613,6,0) ∨ k = (768,27619,1,0) ∨ k = (768,27619,5,0) ∨ k = (768,27620,1,0) ∨ k = (768,27620,3,0) ∨ k = (768,27620,4,0) ∨ k = (768,27620,5,0) ∨ k = (768,27620,6,0) ∨ k = (768,27624,1,0) ∨ k = (768,27624,3,0) ∨ k = (768,27624,4,0) ∨ k = (768,27624,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27613S1O0.box = b := Option.some.inj (sourceP768L27613S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27613S1O0 p w inside
  · subst k
    have same : P768L27613S3O0.box = b := Option.some.inj (sourceP768L27613S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27613S3O0 p w inside
  · subst k
    have same : P768L27613S4O0.box = b := Option.some.inj (sourceP768L27613S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27613S4O0 p w inside
  · subst k
    have same : P768L27613S5O0.box = b := Option.some.inj (sourceP768L27613S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27613S5O0 p w inside
  · subst k
    have same : P768L27613S6O0.box = b := Option.some.inj (sourceP768L27613S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27613S6O0 p w inside
  · subst k
    have same : P768L27619S1O0.box = b := Option.some.inj (sourceP768L27619S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27619S1O0 p w inside
  · subst k
    have same : P768L27619S5O0.box = b := Option.some.inj (sourceP768L27619S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27619S5O0 p w inside
  · subst k
    have same : P768L27620S1O0.box = b := Option.some.inj (sourceP768L27620S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27620S1O0 p w inside
  · subst k
    have same : P768L27620S3O0.box = b := Option.some.inj (sourceP768L27620S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27620S3O0 p w inside
  · subst k
    have same : P768L27620S4O0.box = b := Option.some.inj (sourceP768L27620S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27620S4O0 p w inside
  · subst k
    have same : P768L27620S5O0.box = b := Option.some.inj (sourceP768L27620S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27620S5O0 p w inside
  · subst k
    have same : P768L27620S6O0.box = b := Option.some.inj (sourceP768L27620S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27620S6O0 p w inside
  · subst k
    have same : P768L27624S1O0.box = b := Option.some.inj (sourceP768L27624S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27624S1O0 p w inside
  · subst k
    have same : P768L27624S3O0.box = b := Option.some.inj (sourceP768L27624S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27624S3O0 p w inside
  · subst k
    have same : P768L27624S4O0.box = b := Option.some.inj (sourceP768L27624S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27624S4O0 p w inside
  · subst k
    have same : P768L27624S5O0.box = b := Option.some.inj (sourceP768L27624S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0140.rowP768L27624S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0140
