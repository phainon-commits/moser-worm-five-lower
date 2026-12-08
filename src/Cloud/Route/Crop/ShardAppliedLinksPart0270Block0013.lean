import Cloud.Route.Crop.AppliedLinksPart0270Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,7846,14,0),P270L7846S14O0.box),((270,7848,0,0),P270L7848S0O0.box),((270,7848,1,0),P270L7848S1O0.box),((270,7848,4,0),P270L7848S4O0.box),((270,7848,6,0),P270L7848S6O0.box),((270,7848,7,0),P270L7848S7O0.box),((270,7848,8,0),P270L7848S8O0.box),((270,7849,1,0),P270L7849S1O0.box),((270,7853,0,0),P270L7853S0O0.box),((270,7853,8,0),P270L7853S8O0.box),((270,7857,7,0),P270L7857S7O0.box),((270,7857,8,0),P270L7857S8O0.box),((270,7858,0,0),P270L7858S0O0.box),((270,7859,0,0),P270L7859S0O0.box),((270,7867,0,0),P270L7867S0O0.box),((270,7867,3,0),P270L7867S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L7846S14O0 : source (270,7846,14,0) = some P270L7846S14O0.box := by decide +kernel
theorem sourceP270L7848S0O0 : source (270,7848,0,0) = some P270L7848S0O0.box := by decide +kernel
theorem sourceP270L7848S1O0 : source (270,7848,1,0) = some P270L7848S1O0.box := by decide +kernel
theorem sourceP270L7848S4O0 : source (270,7848,4,0) = some P270L7848S4O0.box := by decide +kernel
theorem sourceP270L7848S6O0 : source (270,7848,6,0) = some P270L7848S6O0.box := by decide +kernel
theorem sourceP270L7848S7O0 : source (270,7848,7,0) = some P270L7848S7O0.box := by decide +kernel
theorem sourceP270L7848S8O0 : source (270,7848,8,0) = some P270L7848S8O0.box := by decide +kernel
theorem sourceP270L7849S1O0 : source (270,7849,1,0) = some P270L7849S1O0.box := by decide +kernel
theorem sourceP270L7853S0O0 : source (270,7853,0,0) = some P270L7853S0O0.box := by decide +kernel
theorem sourceP270L7853S8O0 : source (270,7853,8,0) = some P270L7853S8O0.box := by decide +kernel
theorem sourceP270L7857S7O0 : source (270,7857,7,0) = some P270L7857S7O0.box := by decide +kernel
theorem sourceP270L7857S8O0 : source (270,7857,8,0) = some P270L7857S8O0.box := by decide +kernel
theorem sourceP270L7858S0O0 : source (270,7858,0,0) = some P270L7858S0O0.box := by decide +kernel
theorem sourceP270L7859S0O0 : source (270,7859,0,0) = some P270L7859S0O0.box := by decide +kernel
theorem sourceP270L7867S0O0 : source (270,7867,0,0) = some P270L7867S0O0.box := by decide +kernel
theorem sourceP270L7867S3O0 : source (270,7867,3,0) = some P270L7867S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,7846,14,0) ∨ k = (270,7848,0,0) ∨ k = (270,7848,1,0) ∨ k = (270,7848,4,0) ∨ k = (270,7848,6,0) ∨ k = (270,7848,7,0) ∨ k = (270,7848,8,0) ∨ k = (270,7849,1,0) ∨ k = (270,7853,0,0) ∨ k = (270,7853,8,0) ∨ k = (270,7857,7,0) ∨ k = (270,7857,8,0) ∨ k = (270,7858,0,0) ∨ k = (270,7859,0,0) ∨ k = (270,7867,0,0) ∨ k = (270,7867,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L7846S14O0.box = b := Option.some.inj (sourceP270L7846S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7846S14O0 p w inside
  · subst k
    have same : P270L7848S0O0.box = b := Option.some.inj (sourceP270L7848S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7848S0O0 p w inside
  · subst k
    have same : P270L7848S1O0.box = b := Option.some.inj (sourceP270L7848S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7848S1O0 p w inside
  · subst k
    have same : P270L7848S4O0.box = b := Option.some.inj (sourceP270L7848S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7848S4O0 p w inside
  · subst k
    have same : P270L7848S6O0.box = b := Option.some.inj (sourceP270L7848S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7848S6O0 p w inside
  · subst k
    have same : P270L7848S7O0.box = b := Option.some.inj (sourceP270L7848S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7848S7O0 p w inside
  · subst k
    have same : P270L7848S8O0.box = b := Option.some.inj (sourceP270L7848S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7848S8O0 p w inside
  · subst k
    have same : P270L7849S1O0.box = b := Option.some.inj (sourceP270L7849S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7849S1O0 p w inside
  · subst k
    have same : P270L7853S0O0.box = b := Option.some.inj (sourceP270L7853S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7853S0O0 p w inside
  · subst k
    have same : P270L7853S8O0.box = b := Option.some.inj (sourceP270L7853S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7853S8O0 p w inside
  · subst k
    have same : P270L7857S7O0.box = b := Option.some.inj (sourceP270L7857S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7857S7O0 p w inside
  · subst k
    have same : P270L7857S8O0.box = b := Option.some.inj (sourceP270L7857S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7857S8O0 p w inside
  · subst k
    have same : P270L7858S0O0.box = b := Option.some.inj (sourceP270L7858S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7858S0O0 p w inside
  · subst k
    have same : P270L7859S0O0.box = b := Option.some.inj (sourceP270L7859S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7859S0O0 p w inside
  · subst k
    have same : P270L7867S0O0.box = b := Option.some.inj (sourceP270L7867S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7867S0O0 p w inside
  · subst k
    have same : P270L7867S3O0.box = b := Option.some.inj (sourceP270L7867S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0013.rowP270L7867S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0013
