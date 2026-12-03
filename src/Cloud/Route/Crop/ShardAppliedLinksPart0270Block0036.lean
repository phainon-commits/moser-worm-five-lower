import Cloud.Route.Crop.AppliedLinksPart0270Block0036
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8563,14,0),P270L8563S14O0.box),((270,8564,1,0),P270L8564S1O0.box),((270,8568,0,0),P270L8568S0O0.box),((270,8568,1,0),P270L8568S1O0.box),((270,8568,3,0),P270L8568S3O0.box),((270,8568,4,0),P270L8568S4O0.box),((270,8568,6,0),P270L8568S6O0.box),((270,8574,0,0),P270L8574S0O0.box),((270,8574,1,0),P270L8574S1O0.box),((270,8574,4,0),P270L8574S4O0.box),((270,8578,0,0),P270L8578S0O0.box),((270,8578,1,0),P270L8578S1O0.box),((270,8578,2,0),P270L8578S2O0.box),((270,8578,3,0),P270L8578S3O0.box),((270,8585,0,0),P270L8585S0O0.box),((270,8585,1,0),P270L8585S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8563S14O0 : source (270,8563,14,0) = some P270L8563S14O0.box := by decide +kernel
theorem sourceP270L8564S1O0 : source (270,8564,1,0) = some P270L8564S1O0.box := by decide +kernel
theorem sourceP270L8568S0O0 : source (270,8568,0,0) = some P270L8568S0O0.box := by decide +kernel
theorem sourceP270L8568S1O0 : source (270,8568,1,0) = some P270L8568S1O0.box := by decide +kernel
theorem sourceP270L8568S3O0 : source (270,8568,3,0) = some P270L8568S3O0.box := by decide +kernel
theorem sourceP270L8568S4O0 : source (270,8568,4,0) = some P270L8568S4O0.box := by decide +kernel
theorem sourceP270L8568S6O0 : source (270,8568,6,0) = some P270L8568S6O0.box := by decide +kernel
theorem sourceP270L8574S0O0 : source (270,8574,0,0) = some P270L8574S0O0.box := by decide +kernel
theorem sourceP270L8574S1O0 : source (270,8574,1,0) = some P270L8574S1O0.box := by decide +kernel
theorem sourceP270L8574S4O0 : source (270,8574,4,0) = some P270L8574S4O0.box := by decide +kernel
theorem sourceP270L8578S0O0 : source (270,8578,0,0) = some P270L8578S0O0.box := by decide +kernel
theorem sourceP270L8578S1O0 : source (270,8578,1,0) = some P270L8578S1O0.box := by decide +kernel
theorem sourceP270L8578S2O0 : source (270,8578,2,0) = some P270L8578S2O0.box := by decide +kernel
theorem sourceP270L8578S3O0 : source (270,8578,3,0) = some P270L8578S3O0.box := by decide +kernel
theorem sourceP270L8585S0O0 : source (270,8585,0,0) = some P270L8585S0O0.box := by decide +kernel
theorem sourceP270L8585S1O0 : source (270,8585,1,0) = some P270L8585S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8563,14,0) ∨ k = (270,8564,1,0) ∨ k = (270,8568,0,0) ∨ k = (270,8568,1,0) ∨ k = (270,8568,3,0) ∨ k = (270,8568,4,0) ∨ k = (270,8568,6,0) ∨ k = (270,8574,0,0) ∨ k = (270,8574,1,0) ∨ k = (270,8574,4,0) ∨ k = (270,8578,0,0) ∨ k = (270,8578,1,0) ∨ k = (270,8578,2,0) ∨ k = (270,8578,3,0) ∨ k = (270,8585,0,0) ∨ k = (270,8585,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8563S14O0.box = b := Option.some.inj (sourceP270L8563S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8563S14O0 p w inside
  · subst k
    have same : P270L8564S1O0.box = b := Option.some.inj (sourceP270L8564S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8564S1O0 p w inside
  · subst k
    have same : P270L8568S0O0.box = b := Option.some.inj (sourceP270L8568S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8568S0O0 p w inside
  · subst k
    have same : P270L8568S1O0.box = b := Option.some.inj (sourceP270L8568S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8568S1O0 p w inside
  · subst k
    have same : P270L8568S3O0.box = b := Option.some.inj (sourceP270L8568S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8568S3O0 p w inside
  · subst k
    have same : P270L8568S4O0.box = b := Option.some.inj (sourceP270L8568S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8568S4O0 p w inside
  · subst k
    have same : P270L8568S6O0.box = b := Option.some.inj (sourceP270L8568S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8568S6O0 p w inside
  · subst k
    have same : P270L8574S0O0.box = b := Option.some.inj (sourceP270L8574S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8574S0O0 p w inside
  · subst k
    have same : P270L8574S1O0.box = b := Option.some.inj (sourceP270L8574S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8574S1O0 p w inside
  · subst k
    have same : P270L8574S4O0.box = b := Option.some.inj (sourceP270L8574S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8574S4O0 p w inside
  · subst k
    have same : P270L8578S0O0.box = b := Option.some.inj (sourceP270L8578S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8578S0O0 p w inside
  · subst k
    have same : P270L8578S1O0.box = b := Option.some.inj (sourceP270L8578S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8578S1O0 p w inside
  · subst k
    have same : P270L8578S2O0.box = b := Option.some.inj (sourceP270L8578S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8578S2O0 p w inside
  · subst k
    have same : P270L8578S3O0.box = b := Option.some.inj (sourceP270L8578S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8578S3O0 p w inside
  · subst k
    have same : P270L8585S0O0.box = b := Option.some.inj (sourceP270L8585S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8585S0O0 p w inside
  · subst k
    have same : P270L8585S1O0.box = b := Option.some.inj (sourceP270L8585S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0036.rowP270L8585S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0036
