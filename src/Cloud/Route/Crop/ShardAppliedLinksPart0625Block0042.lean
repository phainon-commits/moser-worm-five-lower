import Cloud.Route.Crop.AppliedLinksPart0625Block0042
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0042
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5936,3,0),P625L5936S3O0.box),((625,5938,8,0),P625L5938S8O0.box),((625,5938,10,0),P625L5938S10O0.box),((625,5946,3,0),P625L5946S3O0.box),((625,5946,13,0),P625L5946S13O0.box),((625,5957,0,0),P625L5957S0O0.box),((625,6184,0,0),P625L6184S0O0.box),((625,6234,1,0),P625L6234S1O0.box),((625,6398,5,0),P625L6398S5O0.box),((625,6398,9,0),P625L6398S9O0.box),((625,6408,5,0),P625L6408S5O0.box),((625,6408,13,0),P625L6408S13O0.box),((625,6416,3,0),P625L6416S3O0.box),((625,6416,15,0),P625L6416S15O0.box),((625,6416,20,0),P625L6416S20O0.box),((625,6428,0,0),P625L6428S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5936S3O0 : source (625,5936,3,0) = some P625L5936S3O0.box := by decide +kernel
theorem sourceP625L5938S8O0 : source (625,5938,8,0) = some P625L5938S8O0.box := by decide +kernel
theorem sourceP625L5938S10O0 : source (625,5938,10,0) = some P625L5938S10O0.box := by decide +kernel
theorem sourceP625L5946S3O0 : source (625,5946,3,0) = some P625L5946S3O0.box := by decide +kernel
theorem sourceP625L5946S13O0 : source (625,5946,13,0) = some P625L5946S13O0.box := by decide +kernel
theorem sourceP625L5957S0O0 : source (625,5957,0,0) = some P625L5957S0O0.box := by decide +kernel
theorem sourceP625L6184S0O0 : source (625,6184,0,0) = some P625L6184S0O0.box := by decide +kernel
theorem sourceP625L6234S1O0 : source (625,6234,1,0) = some P625L6234S1O0.box := by decide +kernel
theorem sourceP625L6398S5O0 : source (625,6398,5,0) = some P625L6398S5O0.box := by decide +kernel
theorem sourceP625L6398S9O0 : source (625,6398,9,0) = some P625L6398S9O0.box := by decide +kernel
theorem sourceP625L6408S5O0 : source (625,6408,5,0) = some P625L6408S5O0.box := by decide +kernel
theorem sourceP625L6408S13O0 : source (625,6408,13,0) = some P625L6408S13O0.box := by decide +kernel
theorem sourceP625L6416S3O0 : source (625,6416,3,0) = some P625L6416S3O0.box := by decide +kernel
theorem sourceP625L6416S15O0 : source (625,6416,15,0) = some P625L6416S15O0.box := by decide +kernel
theorem sourceP625L6416S20O0 : source (625,6416,20,0) = some P625L6416S20O0.box := by decide +kernel
theorem sourceP625L6428S0O0 : source (625,6428,0,0) = some P625L6428S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5936,3,0) ∨ k = (625,5938,8,0) ∨ k = (625,5938,10,0) ∨ k = (625,5946,3,0) ∨ k = (625,5946,13,0) ∨ k = (625,5957,0,0) ∨ k = (625,6184,0,0) ∨ k = (625,6234,1,0) ∨ k = (625,6398,5,0) ∨ k = (625,6398,9,0) ∨ k = (625,6408,5,0) ∨ k = (625,6408,13,0) ∨ k = (625,6416,3,0) ∨ k = (625,6416,15,0) ∨ k = (625,6416,20,0) ∨ k = (625,6428,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5936S3O0.box = b := Option.some.inj (sourceP625L5936S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L5936S3O0 p w inside
  · subst k
    have same : P625L5938S8O0.box = b := Option.some.inj (sourceP625L5938S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L5938S8O0 p w inside
  · subst k
    have same : P625L5938S10O0.box = b := Option.some.inj (sourceP625L5938S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L5938S10O0 p w inside
  · subst k
    have same : P625L5946S3O0.box = b := Option.some.inj (sourceP625L5946S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L5946S3O0 p w inside
  · subst k
    have same : P625L5946S13O0.box = b := Option.some.inj (sourceP625L5946S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L5946S13O0 p w inside
  · subst k
    have same : P625L5957S0O0.box = b := Option.some.inj (sourceP625L5957S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L5957S0O0 p w inside
  · subst k
    have same : P625L6184S0O0.box = b := Option.some.inj (sourceP625L6184S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L6184S0O0 p w inside
  · subst k
    have same : P625L6234S1O0.box = b := Option.some.inj (sourceP625L6234S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L6234S1O0 p w inside
  · subst k
    have same : P625L6398S5O0.box = b := Option.some.inj (sourceP625L6398S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L6398S5O0 p w inside
  · subst k
    have same : P625L6398S9O0.box = b := Option.some.inj (sourceP625L6398S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L6398S9O0 p w inside
  · subst k
    have same : P625L6408S5O0.box = b := Option.some.inj (sourceP625L6408S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L6408S5O0 p w inside
  · subst k
    have same : P625L6408S13O0.box = b := Option.some.inj (sourceP625L6408S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L6408S13O0 p w inside
  · subst k
    have same : P625L6416S3O0.box = b := Option.some.inj (sourceP625L6416S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L6416S3O0 p w inside
  · subst k
    have same : P625L6416S15O0.box = b := Option.some.inj (sourceP625L6416S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L6416S15O0 p w inside
  · subst k
    have same : P625L6416S20O0.box = b := Option.some.inj (sourceP625L6416S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L6416S20O0 p w inside
  · subst k
    have same : P625L6428S0O0.box = b := Option.some.inj (sourceP625L6428S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0042.rowP625L6428S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0042
