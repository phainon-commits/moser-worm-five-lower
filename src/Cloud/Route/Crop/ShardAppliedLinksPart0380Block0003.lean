import Cloud.Route.Crop.AppliedLinksPart0380Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((380,355,0,0),P380L355S0O0.box),((380,355,1,0),P380L355S1O0.box),((380,355,2,0),P380L355S2O0.box),((380,355,3,0),P380L355S3O0.box),((380,355,4,0),P380L355S4O0.box),((380,355,5,0),P380L355S5O0.box),((380,355,6,0),P380L355S6O0.box),((380,355,7,0),P380L355S7O0.box),((380,355,8,0),P380L355S8O0.box),((380,355,9,0),P380L355S9O0.box),((380,415,0,0),P380L415S0O0.box),((380,429,0,0),P380L429S0O0.box),((380,429,1,0),P380L429S1O0.box),((380,539,0,0),P380L539S0O0.box),((380,539,1,0),P380L539S1O0.box),((380,1193,0,0),P380L1193S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP380L355S0O0 : source (380,355,0,0) = some P380L355S0O0.box := by decide +kernel
theorem sourceP380L355S1O0 : source (380,355,1,0) = some P380L355S1O0.box := by decide +kernel
theorem sourceP380L355S2O0 : source (380,355,2,0) = some P380L355S2O0.box := by decide +kernel
theorem sourceP380L355S3O0 : source (380,355,3,0) = some P380L355S3O0.box := by decide +kernel
theorem sourceP380L355S4O0 : source (380,355,4,0) = some P380L355S4O0.box := by decide +kernel
theorem sourceP380L355S5O0 : source (380,355,5,0) = some P380L355S5O0.box := by decide +kernel
theorem sourceP380L355S6O0 : source (380,355,6,0) = some P380L355S6O0.box := by decide +kernel
theorem sourceP380L355S7O0 : source (380,355,7,0) = some P380L355S7O0.box := by decide +kernel
theorem sourceP380L355S8O0 : source (380,355,8,0) = some P380L355S8O0.box := by decide +kernel
theorem sourceP380L355S9O0 : source (380,355,9,0) = some P380L355S9O0.box := by decide +kernel
theorem sourceP380L415S0O0 : source (380,415,0,0) = some P380L415S0O0.box := by decide +kernel
theorem sourceP380L429S0O0 : source (380,429,0,0) = some P380L429S0O0.box := by decide +kernel
theorem sourceP380L429S1O0 : source (380,429,1,0) = some P380L429S1O0.box := by decide +kernel
theorem sourceP380L539S0O0 : source (380,539,0,0) = some P380L539S0O0.box := by decide +kernel
theorem sourceP380L539S1O0 : source (380,539,1,0) = some P380L539S1O0.box := by decide +kernel
theorem sourceP380L1193S0O0 : source (380,1193,0,0) = some P380L1193S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (380,355,0,0) ∨ k = (380,355,1,0) ∨ k = (380,355,2,0) ∨ k = (380,355,3,0) ∨ k = (380,355,4,0) ∨ k = (380,355,5,0) ∨ k = (380,355,6,0) ∨ k = (380,355,7,0) ∨ k = (380,355,8,0) ∨ k = (380,355,9,0) ∨ k = (380,415,0,0) ∨ k = (380,429,0,0) ∨ k = (380,429,1,0) ∨ k = (380,539,0,0) ∨ k = (380,539,1,0) ∨ k = (380,1193,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0380.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P380L355S0O0.box = b := Option.some.inj (sourceP380L355S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L355S0O0 p w inside
  · subst k
    have same : P380L355S1O0.box = b := Option.some.inj (sourceP380L355S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L355S1O0 p w inside
  · subst k
    have same : P380L355S2O0.box = b := Option.some.inj (sourceP380L355S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L355S2O0 p w inside
  · subst k
    have same : P380L355S3O0.box = b := Option.some.inj (sourceP380L355S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L355S3O0 p w inside
  · subst k
    have same : P380L355S4O0.box = b := Option.some.inj (sourceP380L355S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L355S4O0 p w inside
  · subst k
    have same : P380L355S5O0.box = b := Option.some.inj (sourceP380L355S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L355S5O0 p w inside
  · subst k
    have same : P380L355S6O0.box = b := Option.some.inj (sourceP380L355S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L355S6O0 p w inside
  · subst k
    have same : P380L355S7O0.box = b := Option.some.inj (sourceP380L355S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L355S7O0 p w inside
  · subst k
    have same : P380L355S8O0.box = b := Option.some.inj (sourceP380L355S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L355S8O0 p w inside
  · subst k
    have same : P380L355S9O0.box = b := Option.some.inj (sourceP380L355S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L355S9O0 p w inside
  · subst k
    have same : P380L415S0O0.box = b := Option.some.inj (sourceP380L415S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L415S0O0 p w inside
  · subst k
    have same : P380L429S0O0.box = b := Option.some.inj (sourceP380L429S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L429S0O0 p w inside
  · subst k
    have same : P380L429S1O0.box = b := Option.some.inj (sourceP380L429S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L429S1O0 p w inside
  · subst k
    have same : P380L539S0O0.box = b := Option.some.inj (sourceP380L539S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L539S0O0 p w inside
  · subst k
    have same : P380L539S1O0.box = b := Option.some.inj (sourceP380L539S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L539S1O0 p w inside
  · subst k
    have same : P380L1193S0O0.box = b := Option.some.inj (sourceP380L1193S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0003.rowP380L1193S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0003
