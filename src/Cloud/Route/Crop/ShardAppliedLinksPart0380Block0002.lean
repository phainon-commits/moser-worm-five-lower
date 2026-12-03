import Cloud.Route.Crop.AppliedLinksPart0380Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((380,202,2,0),P380L202S2O0.box),((380,202,3,0),P380L202S3O0.box),((380,203,0,0),P380L203S0O0.box),((380,203,1,0),P380L203S1O0.box),((380,203,2,0),P380L203S2O0.box),((380,203,3,0),P380L203S3O0.box),((380,203,6,0),P380L203S6O0.box),((380,203,8,0),P380L203S8O0.box),((380,217,0,0),P380L217S0O0.box),((380,217,1,0),P380L217S1O0.box),((380,217,3,0),P380L217S3O0.box),((380,224,0,0),P380L224S0O0.box),((380,224,1,0),P380L224S1O0.box),((380,224,2,0),P380L224S2O0.box),((380,224,5,0),P380L224S5O0.box),((380,224,7,0),P380L224S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP380L202S2O0 : source (380,202,2,0) = some P380L202S2O0.box := by decide +kernel
theorem sourceP380L202S3O0 : source (380,202,3,0) = some P380L202S3O0.box := by decide +kernel
theorem sourceP380L203S0O0 : source (380,203,0,0) = some P380L203S0O0.box := by decide +kernel
theorem sourceP380L203S1O0 : source (380,203,1,0) = some P380L203S1O0.box := by decide +kernel
theorem sourceP380L203S2O0 : source (380,203,2,0) = some P380L203S2O0.box := by decide +kernel
theorem sourceP380L203S3O0 : source (380,203,3,0) = some P380L203S3O0.box := by decide +kernel
theorem sourceP380L203S6O0 : source (380,203,6,0) = some P380L203S6O0.box := by decide +kernel
theorem sourceP380L203S8O0 : source (380,203,8,0) = some P380L203S8O0.box := by decide +kernel
theorem sourceP380L217S0O0 : source (380,217,0,0) = some P380L217S0O0.box := by decide +kernel
theorem sourceP380L217S1O0 : source (380,217,1,0) = some P380L217S1O0.box := by decide +kernel
theorem sourceP380L217S3O0 : source (380,217,3,0) = some P380L217S3O0.box := by decide +kernel
theorem sourceP380L224S0O0 : source (380,224,0,0) = some P380L224S0O0.box := by decide +kernel
theorem sourceP380L224S1O0 : source (380,224,1,0) = some P380L224S1O0.box := by decide +kernel
theorem sourceP380L224S2O0 : source (380,224,2,0) = some P380L224S2O0.box := by decide +kernel
theorem sourceP380L224S5O0 : source (380,224,5,0) = some P380L224S5O0.box := by decide +kernel
theorem sourceP380L224S7O0 : source (380,224,7,0) = some P380L224S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (380,202,2,0) ∨ k = (380,202,3,0) ∨ k = (380,203,0,0) ∨ k = (380,203,1,0) ∨ k = (380,203,2,0) ∨ k = (380,203,3,0) ∨ k = (380,203,6,0) ∨ k = (380,203,8,0) ∨ k = (380,217,0,0) ∨ k = (380,217,1,0) ∨ k = (380,217,3,0) ∨ k = (380,224,0,0) ∨ k = (380,224,1,0) ∨ k = (380,224,2,0) ∨ k = (380,224,5,0) ∨ k = (380,224,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0380.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P380L202S2O0.box = b := Option.some.inj (sourceP380L202S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L202S2O0 p w inside
  · subst k
    have same : P380L202S3O0.box = b := Option.some.inj (sourceP380L202S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L202S3O0 p w inside
  · subst k
    have same : P380L203S0O0.box = b := Option.some.inj (sourceP380L203S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L203S0O0 p w inside
  · subst k
    have same : P380L203S1O0.box = b := Option.some.inj (sourceP380L203S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L203S1O0 p w inside
  · subst k
    have same : P380L203S2O0.box = b := Option.some.inj (sourceP380L203S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L203S2O0 p w inside
  · subst k
    have same : P380L203S3O0.box = b := Option.some.inj (sourceP380L203S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L203S3O0 p w inside
  · subst k
    have same : P380L203S6O0.box = b := Option.some.inj (sourceP380L203S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L203S6O0 p w inside
  · subst k
    have same : P380L203S8O0.box = b := Option.some.inj (sourceP380L203S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L203S8O0 p w inside
  · subst k
    have same : P380L217S0O0.box = b := Option.some.inj (sourceP380L217S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L217S0O0 p w inside
  · subst k
    have same : P380L217S1O0.box = b := Option.some.inj (sourceP380L217S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L217S1O0 p w inside
  · subst k
    have same : P380L217S3O0.box = b := Option.some.inj (sourceP380L217S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L217S3O0 p w inside
  · subst k
    have same : P380L224S0O0.box = b := Option.some.inj (sourceP380L224S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L224S0O0 p w inside
  · subst k
    have same : P380L224S1O0.box = b := Option.some.inj (sourceP380L224S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L224S1O0 p w inside
  · subst k
    have same : P380L224S2O0.box = b := Option.some.inj (sourceP380L224S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L224S2O0 p w inside
  · subst k
    have same : P380L224S5O0.box = b := Option.some.inj (sourceP380L224S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L224S5O0 p w inside
  · subst k
    have same : P380L224S7O0.box = b := Option.some.inj (sourceP380L224S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0002.rowP380L224S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0002
