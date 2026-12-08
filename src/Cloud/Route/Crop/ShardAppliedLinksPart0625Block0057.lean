import Cloud.Route.Crop.AppliedLinksPart0625Block0057
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0057
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,8769,4,0),P625L8769S4O0.box),((625,8775,0,0),P625L8775S0O0.box),((625,8785,0,0),P625L8785S0O0.box),((625,8785,1,0),P625L8785S1O0.box),((625,8797,0,0),P625L8797S0O0.box),((625,8992,9,0),P625L8992S9O0.box),((625,9384,0,0),P625L9384S0O0.box),((625,9386,0,0),P625L9386S0O0.box),((625,9528,0,0),P625L9528S0O0.box),((625,9528,1,0),P625L9528S1O0.box),((625,9528,2,0),P625L9528S2O0.box),((625,9528,3,0),P625L9528S3O0.box),((625,9528,4,0),P625L9528S4O0.box),((625,9528,5,0),P625L9528S5O0.box),((625,9562,0,0),P625L9562S0O0.box),((625,9562,3,0),P625L9562S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L8769S4O0 : source (625,8769,4,0) = some P625L8769S4O0.box := by decide +kernel
theorem sourceP625L8775S0O0 : source (625,8775,0,0) = some P625L8775S0O0.box := by decide +kernel
theorem sourceP625L8785S0O0 : source (625,8785,0,0) = some P625L8785S0O0.box := by decide +kernel
theorem sourceP625L8785S1O0 : source (625,8785,1,0) = some P625L8785S1O0.box := by decide +kernel
theorem sourceP625L8797S0O0 : source (625,8797,0,0) = some P625L8797S0O0.box := by decide +kernel
theorem sourceP625L8992S9O0 : source (625,8992,9,0) = some P625L8992S9O0.box := by decide +kernel
theorem sourceP625L9384S0O0 : source (625,9384,0,0) = some P625L9384S0O0.box := by decide +kernel
theorem sourceP625L9386S0O0 : source (625,9386,0,0) = some P625L9386S0O0.box := by decide +kernel
theorem sourceP625L9528S0O0 : source (625,9528,0,0) = some P625L9528S0O0.box := by decide +kernel
theorem sourceP625L9528S1O0 : source (625,9528,1,0) = some P625L9528S1O0.box := by decide +kernel
theorem sourceP625L9528S2O0 : source (625,9528,2,0) = some P625L9528S2O0.box := by decide +kernel
theorem sourceP625L9528S3O0 : source (625,9528,3,0) = some P625L9528S3O0.box := by decide +kernel
theorem sourceP625L9528S4O0 : source (625,9528,4,0) = some P625L9528S4O0.box := by decide +kernel
theorem sourceP625L9528S5O0 : source (625,9528,5,0) = some P625L9528S5O0.box := by decide +kernel
theorem sourceP625L9562S0O0 : source (625,9562,0,0) = some P625L9562S0O0.box := by decide +kernel
theorem sourceP625L9562S3O0 : source (625,9562,3,0) = some P625L9562S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,8769,4,0) ∨ k = (625,8775,0,0) ∨ k = (625,8785,0,0) ∨ k = (625,8785,1,0) ∨ k = (625,8797,0,0) ∨ k = (625,8992,9,0) ∨ k = (625,9384,0,0) ∨ k = (625,9386,0,0) ∨ k = (625,9528,0,0) ∨ k = (625,9528,1,0) ∨ k = (625,9528,2,0) ∨ k = (625,9528,3,0) ∨ k = (625,9528,4,0) ∨ k = (625,9528,5,0) ∨ k = (625,9562,0,0) ∨ k = (625,9562,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L8769S4O0.box = b := Option.some.inj (sourceP625L8769S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L8769S4O0 p w inside
  · subst k
    have same : P625L8775S0O0.box = b := Option.some.inj (sourceP625L8775S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L8775S0O0 p w inside
  · subst k
    have same : P625L8785S0O0.box = b := Option.some.inj (sourceP625L8785S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L8785S0O0 p w inside
  · subst k
    have same : P625L8785S1O0.box = b := Option.some.inj (sourceP625L8785S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L8785S1O0 p w inside
  · subst k
    have same : P625L8797S0O0.box = b := Option.some.inj (sourceP625L8797S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L8797S0O0 p w inside
  · subst k
    have same : P625L8992S9O0.box = b := Option.some.inj (sourceP625L8992S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L8992S9O0 p w inside
  · subst k
    have same : P625L9384S0O0.box = b := Option.some.inj (sourceP625L9384S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L9384S0O0 p w inside
  · subst k
    have same : P625L9386S0O0.box = b := Option.some.inj (sourceP625L9386S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L9386S0O0 p w inside
  · subst k
    have same : P625L9528S0O0.box = b := Option.some.inj (sourceP625L9528S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L9528S0O0 p w inside
  · subst k
    have same : P625L9528S1O0.box = b := Option.some.inj (sourceP625L9528S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L9528S1O0 p w inside
  · subst k
    have same : P625L9528S2O0.box = b := Option.some.inj (sourceP625L9528S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L9528S2O0 p w inside
  · subst k
    have same : P625L9528S3O0.box = b := Option.some.inj (sourceP625L9528S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L9528S3O0 p w inside
  · subst k
    have same : P625L9528S4O0.box = b := Option.some.inj (sourceP625L9528S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L9528S4O0 p w inside
  · subst k
    have same : P625L9528S5O0.box = b := Option.some.inj (sourceP625L9528S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L9528S5O0 p w inside
  · subst k
    have same : P625L9562S0O0.box = b := Option.some.inj (sourceP625L9562S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L9562S0O0 p w inside
  · subst k
    have same : P625L9562S3O0.box = b := Option.some.inj (sourceP625L9562S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0057.rowP625L9562S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0057
