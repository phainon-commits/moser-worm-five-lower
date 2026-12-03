import Cloud.Route.Crop.AppliedLinksPart0625Block0050
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0050
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,8279,3,0),P625L8279S3O0.box),((625,8279,5,0),P625L8279S5O0.box),((625,8280,0,0),P625L8280S0O0.box),((625,8280,1,0),P625L8280S1O0.box),((625,8280,4,0),P625L8280S4O0.box),((625,8280,6,0),P625L8280S6O0.box),((625,8295,0,0),P625L8295S0O0.box),((625,8295,1,0),P625L8295S1O0.box),((625,8295,3,0),P625L8295S3O0.box),((625,8295,6,0),P625L8295S6O0.box),((625,8307,5,0),P625L8307S5O0.box),((625,8310,1,0),P625L8310S1O0.box),((625,8313,0,0),P625L8313S0O0.box),((625,8313,1,0),P625L8313S1O0.box),((625,8313,3,0),P625L8313S3O0.box),((625,8313,4,0),P625L8313S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L8279S3O0 : source (625,8279,3,0) = some P625L8279S3O0.box := by decide +kernel
theorem sourceP625L8279S5O0 : source (625,8279,5,0) = some P625L8279S5O0.box := by decide +kernel
theorem sourceP625L8280S0O0 : source (625,8280,0,0) = some P625L8280S0O0.box := by decide +kernel
theorem sourceP625L8280S1O0 : source (625,8280,1,0) = some P625L8280S1O0.box := by decide +kernel
theorem sourceP625L8280S4O0 : source (625,8280,4,0) = some P625L8280S4O0.box := by decide +kernel
theorem sourceP625L8280S6O0 : source (625,8280,6,0) = some P625L8280S6O0.box := by decide +kernel
theorem sourceP625L8295S0O0 : source (625,8295,0,0) = some P625L8295S0O0.box := by decide +kernel
theorem sourceP625L8295S1O0 : source (625,8295,1,0) = some P625L8295S1O0.box := by decide +kernel
theorem sourceP625L8295S3O0 : source (625,8295,3,0) = some P625L8295S3O0.box := by decide +kernel
theorem sourceP625L8295S6O0 : source (625,8295,6,0) = some P625L8295S6O0.box := by decide +kernel
theorem sourceP625L8307S5O0 : source (625,8307,5,0) = some P625L8307S5O0.box := by decide +kernel
theorem sourceP625L8310S1O0 : source (625,8310,1,0) = some P625L8310S1O0.box := by decide +kernel
theorem sourceP625L8313S0O0 : source (625,8313,0,0) = some P625L8313S0O0.box := by decide +kernel
theorem sourceP625L8313S1O0 : source (625,8313,1,0) = some P625L8313S1O0.box := by decide +kernel
theorem sourceP625L8313S3O0 : source (625,8313,3,0) = some P625L8313S3O0.box := by decide +kernel
theorem sourceP625L8313S4O0 : source (625,8313,4,0) = some P625L8313S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,8279,3,0) ∨ k = (625,8279,5,0) ∨ k = (625,8280,0,0) ∨ k = (625,8280,1,0) ∨ k = (625,8280,4,0) ∨ k = (625,8280,6,0) ∨ k = (625,8295,0,0) ∨ k = (625,8295,1,0) ∨ k = (625,8295,3,0) ∨ k = (625,8295,6,0) ∨ k = (625,8307,5,0) ∨ k = (625,8310,1,0) ∨ k = (625,8313,0,0) ∨ k = (625,8313,1,0) ∨ k = (625,8313,3,0) ∨ k = (625,8313,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L8279S3O0.box = b := Option.some.inj (sourceP625L8279S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8279S3O0 p w inside
  · subst k
    have same : P625L8279S5O0.box = b := Option.some.inj (sourceP625L8279S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8279S5O0 p w inside
  · subst k
    have same : P625L8280S0O0.box = b := Option.some.inj (sourceP625L8280S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8280S0O0 p w inside
  · subst k
    have same : P625L8280S1O0.box = b := Option.some.inj (sourceP625L8280S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8280S1O0 p w inside
  · subst k
    have same : P625L8280S4O0.box = b := Option.some.inj (sourceP625L8280S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8280S4O0 p w inside
  · subst k
    have same : P625L8280S6O0.box = b := Option.some.inj (sourceP625L8280S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8280S6O0 p w inside
  · subst k
    have same : P625L8295S0O0.box = b := Option.some.inj (sourceP625L8295S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8295S0O0 p w inside
  · subst k
    have same : P625L8295S1O0.box = b := Option.some.inj (sourceP625L8295S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8295S1O0 p w inside
  · subst k
    have same : P625L8295S3O0.box = b := Option.some.inj (sourceP625L8295S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8295S3O0 p w inside
  · subst k
    have same : P625L8295S6O0.box = b := Option.some.inj (sourceP625L8295S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8295S6O0 p w inside
  · subst k
    have same : P625L8307S5O0.box = b := Option.some.inj (sourceP625L8307S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8307S5O0 p w inside
  · subst k
    have same : P625L8310S1O0.box = b := Option.some.inj (sourceP625L8310S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8310S1O0 p w inside
  · subst k
    have same : P625L8313S0O0.box = b := Option.some.inj (sourceP625L8313S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8313S0O0 p w inside
  · subst k
    have same : P625L8313S1O0.box = b := Option.some.inj (sourceP625L8313S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8313S1O0 p w inside
  · subst k
    have same : P625L8313S3O0.box = b := Option.some.inj (sourceP625L8313S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8313S3O0 p w inside
  · subst k
    have same : P625L8313S4O0.box = b := Option.some.inj (sourceP625L8313S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0050.rowP625L8313S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0050
