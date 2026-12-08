import Cloud.Route.Crop.AppliedLinksPart0625Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,2507,0,0),P625L2507S0O0.box),((625,2507,4,0),P625L2507S4O0.box),((625,2510,0,0),P625L2510S0O0.box),((625,2510,1,0),P625L2510S1O0.box),((625,2510,2,0),P625L2510S2O0.box),((625,2510,4,0),P625L2510S4O0.box),((625,2510,6,0),P625L2510S6O0.box),((625,2515,0,0),P625L2515S0O0.box),((625,2515,3,0),P625L2515S3O0.box),((625,2517,1,0),P625L2517S1O0.box),((625,2517,2,0),P625L2517S2O0.box),((625,2518,2,0),P625L2518S2O0.box),((625,2537,1,0),P625L2537S1O0.box),((625,2537,3,0),P625L2537S3O0.box),((625,2539,1,0),P625L2539S1O0.box),((625,2551,3,0),P625L2551S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L2507S0O0 : source (625,2507,0,0) = some P625L2507S0O0.box := by decide +kernel
theorem sourceP625L2507S4O0 : source (625,2507,4,0) = some P625L2507S4O0.box := by decide +kernel
theorem sourceP625L2510S0O0 : source (625,2510,0,0) = some P625L2510S0O0.box := by decide +kernel
theorem sourceP625L2510S1O0 : source (625,2510,1,0) = some P625L2510S1O0.box := by decide +kernel
theorem sourceP625L2510S2O0 : source (625,2510,2,0) = some P625L2510S2O0.box := by decide +kernel
theorem sourceP625L2510S4O0 : source (625,2510,4,0) = some P625L2510S4O0.box := by decide +kernel
theorem sourceP625L2510S6O0 : source (625,2510,6,0) = some P625L2510S6O0.box := by decide +kernel
theorem sourceP625L2515S0O0 : source (625,2515,0,0) = some P625L2515S0O0.box := by decide +kernel
theorem sourceP625L2515S3O0 : source (625,2515,3,0) = some P625L2515S3O0.box := by decide +kernel
theorem sourceP625L2517S1O0 : source (625,2517,1,0) = some P625L2517S1O0.box := by decide +kernel
theorem sourceP625L2517S2O0 : source (625,2517,2,0) = some P625L2517S2O0.box := by decide +kernel
theorem sourceP625L2518S2O0 : source (625,2518,2,0) = some P625L2518S2O0.box := by decide +kernel
theorem sourceP625L2537S1O0 : source (625,2537,1,0) = some P625L2537S1O0.box := by decide +kernel
theorem sourceP625L2537S3O0 : source (625,2537,3,0) = some P625L2537S3O0.box := by decide +kernel
theorem sourceP625L2539S1O0 : source (625,2539,1,0) = some P625L2539S1O0.box := by decide +kernel
theorem sourceP625L2551S3O0 : source (625,2551,3,0) = some P625L2551S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,2507,0,0) ∨ k = (625,2507,4,0) ∨ k = (625,2510,0,0) ∨ k = (625,2510,1,0) ∨ k = (625,2510,2,0) ∨ k = (625,2510,4,0) ∨ k = (625,2510,6,0) ∨ k = (625,2515,0,0) ∨ k = (625,2515,3,0) ∨ k = (625,2517,1,0) ∨ k = (625,2517,2,0) ∨ k = (625,2518,2,0) ∨ k = (625,2537,1,0) ∨ k = (625,2537,3,0) ∨ k = (625,2539,1,0) ∨ k = (625,2551,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L2507S0O0.box = b := Option.some.inj (sourceP625L2507S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2507S0O0 p w inside
  · subst k
    have same : P625L2507S4O0.box = b := Option.some.inj (sourceP625L2507S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2507S4O0 p w inside
  · subst k
    have same : P625L2510S0O0.box = b := Option.some.inj (sourceP625L2510S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2510S0O0 p w inside
  · subst k
    have same : P625L2510S1O0.box = b := Option.some.inj (sourceP625L2510S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2510S1O0 p w inside
  · subst k
    have same : P625L2510S2O0.box = b := Option.some.inj (sourceP625L2510S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2510S2O0 p w inside
  · subst k
    have same : P625L2510S4O0.box = b := Option.some.inj (sourceP625L2510S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2510S4O0 p w inside
  · subst k
    have same : P625L2510S6O0.box = b := Option.some.inj (sourceP625L2510S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2510S6O0 p w inside
  · subst k
    have same : P625L2515S0O0.box = b := Option.some.inj (sourceP625L2515S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2515S0O0 p w inside
  · subst k
    have same : P625L2515S3O0.box = b := Option.some.inj (sourceP625L2515S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2515S3O0 p w inside
  · subst k
    have same : P625L2517S1O0.box = b := Option.some.inj (sourceP625L2517S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2517S1O0 p w inside
  · subst k
    have same : P625L2517S2O0.box = b := Option.some.inj (sourceP625L2517S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2517S2O0 p w inside
  · subst k
    have same : P625L2518S2O0.box = b := Option.some.inj (sourceP625L2518S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2518S2O0 p w inside
  · subst k
    have same : P625L2537S1O0.box = b := Option.some.inj (sourceP625L2537S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2537S1O0 p w inside
  · subst k
    have same : P625L2537S3O0.box = b := Option.some.inj (sourceP625L2537S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2537S3O0 p w inside
  · subst k
    have same : P625L2539S1O0.box = b := Option.some.inj (sourceP625L2539S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2539S1O0 p w inside
  · subst k
    have same : P625L2551S3O0.box = b := Option.some.inj (sourceP625L2551S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0016.rowP625L2551S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0016
