import Cloud.Route.Crop.AppliedLinksPart0302Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((302,369,1,0),P302L369S1O0.box),((302,369,3,0),P302L369S3O0.box),((302,386,0,0),P302L386S0O0.box),((302,386,1,0),P302L386S1O0.box),((302,386,5,0),P302L386S5O0.box),((302,389,0,0),P302L389S0O0.box),((302,389,1,0),P302L389S1O0.box),((302,389,5,0),P302L389S5O0.box),((302,390,2,0),P302L390S2O0.box),((302,424,0,0),P302L424S0O0.box),((302,425,3,0),P302L425S3O0.box),((302,425,6,0),P302L425S6O0.box),((302,426,0,0),P302L426S0O0.box),((302,432,4,0),P302L432S4O0.box),((302,440,3,0),P302L440S3O0.box),((302,440,4,0),P302L440S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP302L369S1O0 : source (302,369,1,0) = some P302L369S1O0.box := by decide +kernel
theorem sourceP302L369S3O0 : source (302,369,3,0) = some P302L369S3O0.box := by decide +kernel
theorem sourceP302L386S0O0 : source (302,386,0,0) = some P302L386S0O0.box := by decide +kernel
theorem sourceP302L386S1O0 : source (302,386,1,0) = some P302L386S1O0.box := by decide +kernel
theorem sourceP302L386S5O0 : source (302,386,5,0) = some P302L386S5O0.box := by decide +kernel
theorem sourceP302L389S0O0 : source (302,389,0,0) = some P302L389S0O0.box := by decide +kernel
theorem sourceP302L389S1O0 : source (302,389,1,0) = some P302L389S1O0.box := by decide +kernel
theorem sourceP302L389S5O0 : source (302,389,5,0) = some P302L389S5O0.box := by decide +kernel
theorem sourceP302L390S2O0 : source (302,390,2,0) = some P302L390S2O0.box := by decide +kernel
theorem sourceP302L424S0O0 : source (302,424,0,0) = some P302L424S0O0.box := by decide +kernel
theorem sourceP302L425S3O0 : source (302,425,3,0) = some P302L425S3O0.box := by decide +kernel
theorem sourceP302L425S6O0 : source (302,425,6,0) = some P302L425S6O0.box := by decide +kernel
theorem sourceP302L426S0O0 : source (302,426,0,0) = some P302L426S0O0.box := by decide +kernel
theorem sourceP302L432S4O0 : source (302,432,4,0) = some P302L432S4O0.box := by decide +kernel
theorem sourceP302L440S3O0 : source (302,440,3,0) = some P302L440S3O0.box := by decide +kernel
theorem sourceP302L440S4O0 : source (302,440,4,0) = some P302L440S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (302,369,1,0) ∨ k = (302,369,3,0) ∨ k = (302,386,0,0) ∨ k = (302,386,1,0) ∨ k = (302,386,5,0) ∨ k = (302,389,0,0) ∨ k = (302,389,1,0) ∨ k = (302,389,5,0) ∨ k = (302,390,2,0) ∨ k = (302,424,0,0) ∨ k = (302,425,3,0) ∨ k = (302,425,6,0) ∨ k = (302,426,0,0) ∨ k = (302,432,4,0) ∨ k = (302,440,3,0) ∨ k = (302,440,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0302.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P302L369S1O0.box = b := Option.some.inj (sourceP302L369S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L369S1O0 p w inside
  · subst k
    have same : P302L369S3O0.box = b := Option.some.inj (sourceP302L369S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L369S3O0 p w inside
  · subst k
    have same : P302L386S0O0.box = b := Option.some.inj (sourceP302L386S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L386S0O0 p w inside
  · subst k
    have same : P302L386S1O0.box = b := Option.some.inj (sourceP302L386S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L386S1O0 p w inside
  · subst k
    have same : P302L386S5O0.box = b := Option.some.inj (sourceP302L386S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L386S5O0 p w inside
  · subst k
    have same : P302L389S0O0.box = b := Option.some.inj (sourceP302L389S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L389S0O0 p w inside
  · subst k
    have same : P302L389S1O0.box = b := Option.some.inj (sourceP302L389S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L389S1O0 p w inside
  · subst k
    have same : P302L389S5O0.box = b := Option.some.inj (sourceP302L389S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L389S5O0 p w inside
  · subst k
    have same : P302L390S2O0.box = b := Option.some.inj (sourceP302L390S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L390S2O0 p w inside
  · subst k
    have same : P302L424S0O0.box = b := Option.some.inj (sourceP302L424S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L424S0O0 p w inside
  · subst k
    have same : P302L425S3O0.box = b := Option.some.inj (sourceP302L425S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L425S3O0 p w inside
  · subst k
    have same : P302L425S6O0.box = b := Option.some.inj (sourceP302L425S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L425S6O0 p w inside
  · subst k
    have same : P302L426S0O0.box = b := Option.some.inj (sourceP302L426S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L426S0O0 p w inside
  · subst k
    have same : P302L432S4O0.box = b := Option.some.inj (sourceP302L432S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L432S4O0 p w inside
  · subst k
    have same : P302L440S3O0.box = b := Option.some.inj (sourceP302L440S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L440S3O0 p w inside
  · subst k
    have same : P302L440S4O0.box = b := Option.some.inj (sourceP302L440S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0001.rowP302L440S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0001
