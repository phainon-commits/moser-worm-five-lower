import Cloud.Route.Crop.AppliedLinksPart0270Block0063
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0063
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,18827,1,0),P270L18827S1O0.box),((270,18896,0,0),P270L18896S0O0.box),((270,18896,1,0),P270L18896S1O0.box),((270,18896,2,0),P270L18896S2O0.box),((270,18896,3,0),P270L18896S3O0.box),((270,18927,0,0),P270L18927S0O0.box),((270,18927,2,0),P270L18927S2O0.box),((270,18927,3,0),P270L18927S3O0.box),((270,19258,0,0),P270L19258S0O0.box),((270,19339,0,0),P270L19339S0O0.box),((270,19339,1,0),P270L19339S1O0.box),((270,19339,3,0),P270L19339S3O0.box),((270,19349,0,0),P270L19349S0O0.box),((270,19349,1,0),P270L19349S1O0.box),((270,19791,0,0),P270L19791S0O0.box),((270,19791,1,0),P270L19791S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L18827S1O0 : source (270,18827,1,0) = some P270L18827S1O0.box := by decide +kernel
theorem sourceP270L18896S0O0 : source (270,18896,0,0) = some P270L18896S0O0.box := by decide +kernel
theorem sourceP270L18896S1O0 : source (270,18896,1,0) = some P270L18896S1O0.box := by decide +kernel
theorem sourceP270L18896S2O0 : source (270,18896,2,0) = some P270L18896S2O0.box := by decide +kernel
theorem sourceP270L18896S3O0 : source (270,18896,3,0) = some P270L18896S3O0.box := by decide +kernel
theorem sourceP270L18927S0O0 : source (270,18927,0,0) = some P270L18927S0O0.box := by decide +kernel
theorem sourceP270L18927S2O0 : source (270,18927,2,0) = some P270L18927S2O0.box := by decide +kernel
theorem sourceP270L18927S3O0 : source (270,18927,3,0) = some P270L18927S3O0.box := by decide +kernel
theorem sourceP270L19258S0O0 : source (270,19258,0,0) = some P270L19258S0O0.box := by decide +kernel
theorem sourceP270L19339S0O0 : source (270,19339,0,0) = some P270L19339S0O0.box := by decide +kernel
theorem sourceP270L19339S1O0 : source (270,19339,1,0) = some P270L19339S1O0.box := by decide +kernel
theorem sourceP270L19339S3O0 : source (270,19339,3,0) = some P270L19339S3O0.box := by decide +kernel
theorem sourceP270L19349S0O0 : source (270,19349,0,0) = some P270L19349S0O0.box := by decide +kernel
theorem sourceP270L19349S1O0 : source (270,19349,1,0) = some P270L19349S1O0.box := by decide +kernel
theorem sourceP270L19791S0O0 : source (270,19791,0,0) = some P270L19791S0O0.box := by decide +kernel
theorem sourceP270L19791S1O0 : source (270,19791,1,0) = some P270L19791S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,18827,1,0) ∨ k = (270,18896,0,0) ∨ k = (270,18896,1,0) ∨ k = (270,18896,2,0) ∨ k = (270,18896,3,0) ∨ k = (270,18927,0,0) ∨ k = (270,18927,2,0) ∨ k = (270,18927,3,0) ∨ k = (270,19258,0,0) ∨ k = (270,19339,0,0) ∨ k = (270,19339,1,0) ∨ k = (270,19339,3,0) ∨ k = (270,19349,0,0) ∨ k = (270,19349,1,0) ∨ k = (270,19791,0,0) ∨ k = (270,19791,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L18827S1O0.box = b := Option.some.inj (sourceP270L18827S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L18827S1O0 p w inside
  · subst k
    have same : P270L18896S0O0.box = b := Option.some.inj (sourceP270L18896S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L18896S0O0 p w inside
  · subst k
    have same : P270L18896S1O0.box = b := Option.some.inj (sourceP270L18896S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L18896S1O0 p w inside
  · subst k
    have same : P270L18896S2O0.box = b := Option.some.inj (sourceP270L18896S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L18896S2O0 p w inside
  · subst k
    have same : P270L18896S3O0.box = b := Option.some.inj (sourceP270L18896S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L18896S3O0 p w inside
  · subst k
    have same : P270L18927S0O0.box = b := Option.some.inj (sourceP270L18927S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L18927S0O0 p w inside
  · subst k
    have same : P270L18927S2O0.box = b := Option.some.inj (sourceP270L18927S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L18927S2O0 p w inside
  · subst k
    have same : P270L18927S3O0.box = b := Option.some.inj (sourceP270L18927S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L18927S3O0 p w inside
  · subst k
    have same : P270L19258S0O0.box = b := Option.some.inj (sourceP270L19258S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L19258S0O0 p w inside
  · subst k
    have same : P270L19339S0O0.box = b := Option.some.inj (sourceP270L19339S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L19339S0O0 p w inside
  · subst k
    have same : P270L19339S1O0.box = b := Option.some.inj (sourceP270L19339S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L19339S1O0 p w inside
  · subst k
    have same : P270L19339S3O0.box = b := Option.some.inj (sourceP270L19339S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L19339S3O0 p w inside
  · subst k
    have same : P270L19349S0O0.box = b := Option.some.inj (sourceP270L19349S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L19349S0O0 p w inside
  · subst k
    have same : P270L19349S1O0.box = b := Option.some.inj (sourceP270L19349S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L19349S1O0 p w inside
  · subst k
    have same : P270L19791S0O0.box = b := Option.some.inj (sourceP270L19791S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L19791S0O0 p w inside
  · subst k
    have same : P270L19791S1O0.box = b := Option.some.inj (sourceP270L19791S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0063.rowP270L19791S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0063
