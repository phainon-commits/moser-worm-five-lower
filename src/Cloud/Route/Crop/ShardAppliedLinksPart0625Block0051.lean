import Cloud.Route.Crop.AppliedLinksPart0625Block0051
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0051
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,8313,9,0),P625L8313S9O0.box),((625,8313,10,0),P625L8313S10O0.box),((625,8313,11,0),P625L8313S11O0.box),((625,8313,12,0),P625L8313S12O0.box),((625,8313,17,0),P625L8313S17O0.box),((625,8313,18,0),P625L8313S18O0.box),((625,8315,1,0),P625L8315S1O0.box),((625,8316,5,0),P625L8316S5O0.box),((625,8316,6,0),P625L8316S6O0.box),((625,8316,15,0),P625L8316S15O0.box),((625,8316,16,0),P625L8316S16O0.box),((625,8317,1,0),P625L8317S1O0.box),((625,8317,2,0),P625L8317S2O0.box),((625,8317,3,0),P625L8317S3O0.box),((625,8317,4,0),P625L8317S4O0.box),((625,8327,0,0),P625L8327S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L8313S9O0 : source (625,8313,9,0) = some P625L8313S9O0.box := by decide +kernel
theorem sourceP625L8313S10O0 : source (625,8313,10,0) = some P625L8313S10O0.box := by decide +kernel
theorem sourceP625L8313S11O0 : source (625,8313,11,0) = some P625L8313S11O0.box := by decide +kernel
theorem sourceP625L8313S12O0 : source (625,8313,12,0) = some P625L8313S12O0.box := by decide +kernel
theorem sourceP625L8313S17O0 : source (625,8313,17,0) = some P625L8313S17O0.box := by decide +kernel
theorem sourceP625L8313S18O0 : source (625,8313,18,0) = some P625L8313S18O0.box := by decide +kernel
theorem sourceP625L8315S1O0 : source (625,8315,1,0) = some P625L8315S1O0.box := by decide +kernel
theorem sourceP625L8316S5O0 : source (625,8316,5,0) = some P625L8316S5O0.box := by decide +kernel
theorem sourceP625L8316S6O0 : source (625,8316,6,0) = some P625L8316S6O0.box := by decide +kernel
theorem sourceP625L8316S15O0 : source (625,8316,15,0) = some P625L8316S15O0.box := by decide +kernel
theorem sourceP625L8316S16O0 : source (625,8316,16,0) = some P625L8316S16O0.box := by decide +kernel
theorem sourceP625L8317S1O0 : source (625,8317,1,0) = some P625L8317S1O0.box := by decide +kernel
theorem sourceP625L8317S2O0 : source (625,8317,2,0) = some P625L8317S2O0.box := by decide +kernel
theorem sourceP625L8317S3O0 : source (625,8317,3,0) = some P625L8317S3O0.box := by decide +kernel
theorem sourceP625L8317S4O0 : source (625,8317,4,0) = some P625L8317S4O0.box := by decide +kernel
theorem sourceP625L8327S0O0 : source (625,8327,0,0) = some P625L8327S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,8313,9,0) ∨ k = (625,8313,10,0) ∨ k = (625,8313,11,0) ∨ k = (625,8313,12,0) ∨ k = (625,8313,17,0) ∨ k = (625,8313,18,0) ∨ k = (625,8315,1,0) ∨ k = (625,8316,5,0) ∨ k = (625,8316,6,0) ∨ k = (625,8316,15,0) ∨ k = (625,8316,16,0) ∨ k = (625,8317,1,0) ∨ k = (625,8317,2,0) ∨ k = (625,8317,3,0) ∨ k = (625,8317,4,0) ∨ k = (625,8327,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L8313S9O0.box = b := Option.some.inj (sourceP625L8313S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8313S9O0 p w inside
  · subst k
    have same : P625L8313S10O0.box = b := Option.some.inj (sourceP625L8313S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8313S10O0 p w inside
  · subst k
    have same : P625L8313S11O0.box = b := Option.some.inj (sourceP625L8313S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8313S11O0 p w inside
  · subst k
    have same : P625L8313S12O0.box = b := Option.some.inj (sourceP625L8313S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8313S12O0 p w inside
  · subst k
    have same : P625L8313S17O0.box = b := Option.some.inj (sourceP625L8313S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8313S17O0 p w inside
  · subst k
    have same : P625L8313S18O0.box = b := Option.some.inj (sourceP625L8313S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8313S18O0 p w inside
  · subst k
    have same : P625L8315S1O0.box = b := Option.some.inj (sourceP625L8315S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8315S1O0 p w inside
  · subst k
    have same : P625L8316S5O0.box = b := Option.some.inj (sourceP625L8316S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8316S5O0 p w inside
  · subst k
    have same : P625L8316S6O0.box = b := Option.some.inj (sourceP625L8316S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8316S6O0 p w inside
  · subst k
    have same : P625L8316S15O0.box = b := Option.some.inj (sourceP625L8316S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8316S15O0 p w inside
  · subst k
    have same : P625L8316S16O0.box = b := Option.some.inj (sourceP625L8316S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8316S16O0 p w inside
  · subst k
    have same : P625L8317S1O0.box = b := Option.some.inj (sourceP625L8317S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8317S1O0 p w inside
  · subst k
    have same : P625L8317S2O0.box = b := Option.some.inj (sourceP625L8317S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8317S2O0 p w inside
  · subst k
    have same : P625L8317S3O0.box = b := Option.some.inj (sourceP625L8317S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8317S3O0 p w inside
  · subst k
    have same : P625L8317S4O0.box = b := Option.some.inj (sourceP625L8317S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8317S4O0 p w inside
  · subst k
    have same : P625L8327S0O0.box = b := Option.some.inj (sourceP625L8327S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0051.rowP625L8327S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0051
