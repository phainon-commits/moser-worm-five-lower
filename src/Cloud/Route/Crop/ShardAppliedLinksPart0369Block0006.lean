import Cloud.Route.Crop.AppliedLinksPart0369Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,1177,8,0),P369L1177S8O0.box),((369,1177,9,0),P369L1177S9O0.box),((369,1188,0,0),P369L1188S0O0.box),((369,1200,1,0),P369L1200S1O0.box),((369,1200,3,0),P369L1200S3O0.box),((369,1200,12,0),P369L1200S12O0.box),((369,1212,4,0),P369L1212S4O0.box),((369,1212,5,0),P369L1212S5O0.box),((369,1241,21,0),P369L1241S21O0.box),((369,1241,24,0),P369L1241S24O0.box),((369,1241,25,0),P369L1241S25O0.box),((369,1241,36,0),P369L1241S36O0.box),((369,1241,38,0),P369L1241S38O0.box),((369,1245,0,0),P369L1245S0O0.box),((369,1245,9,0),P369L1245S9O0.box),((369,1246,0,0),P369L1246S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L1177S8O0 : source (369,1177,8,0) = some P369L1177S8O0.box := by decide +kernel
theorem sourceP369L1177S9O0 : source (369,1177,9,0) = some P369L1177S9O0.box := by decide +kernel
theorem sourceP369L1188S0O0 : source (369,1188,0,0) = some P369L1188S0O0.box := by decide +kernel
theorem sourceP369L1200S1O0 : source (369,1200,1,0) = some P369L1200S1O0.box := by decide +kernel
theorem sourceP369L1200S3O0 : source (369,1200,3,0) = some P369L1200S3O0.box := by decide +kernel
theorem sourceP369L1200S12O0 : source (369,1200,12,0) = some P369L1200S12O0.box := by decide +kernel
theorem sourceP369L1212S4O0 : source (369,1212,4,0) = some P369L1212S4O0.box := by decide +kernel
theorem sourceP369L1212S5O0 : source (369,1212,5,0) = some P369L1212S5O0.box := by decide +kernel
theorem sourceP369L1241S21O0 : source (369,1241,21,0) = some P369L1241S21O0.box := by decide +kernel
theorem sourceP369L1241S24O0 : source (369,1241,24,0) = some P369L1241S24O0.box := by decide +kernel
theorem sourceP369L1241S25O0 : source (369,1241,25,0) = some P369L1241S25O0.box := by decide +kernel
theorem sourceP369L1241S36O0 : source (369,1241,36,0) = some P369L1241S36O0.box := by decide +kernel
theorem sourceP369L1241S38O0 : source (369,1241,38,0) = some P369L1241S38O0.box := by decide +kernel
theorem sourceP369L1245S0O0 : source (369,1245,0,0) = some P369L1245S0O0.box := by decide +kernel
theorem sourceP369L1245S9O0 : source (369,1245,9,0) = some P369L1245S9O0.box := by decide +kernel
theorem sourceP369L1246S0O0 : source (369,1246,0,0) = some P369L1246S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,1177,8,0) ∨ k = (369,1177,9,0) ∨ k = (369,1188,0,0) ∨ k = (369,1200,1,0) ∨ k = (369,1200,3,0) ∨ k = (369,1200,12,0) ∨ k = (369,1212,4,0) ∨ k = (369,1212,5,0) ∨ k = (369,1241,21,0) ∨ k = (369,1241,24,0) ∨ k = (369,1241,25,0) ∨ k = (369,1241,36,0) ∨ k = (369,1241,38,0) ∨ k = (369,1245,0,0) ∨ k = (369,1245,9,0) ∨ k = (369,1246,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L1177S8O0.box = b := Option.some.inj (sourceP369L1177S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1177S8O0 p w inside
  · subst k
    have same : P369L1177S9O0.box = b := Option.some.inj (sourceP369L1177S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1177S9O0 p w inside
  · subst k
    have same : P369L1188S0O0.box = b := Option.some.inj (sourceP369L1188S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1188S0O0 p w inside
  · subst k
    have same : P369L1200S1O0.box = b := Option.some.inj (sourceP369L1200S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1200S1O0 p w inside
  · subst k
    have same : P369L1200S3O0.box = b := Option.some.inj (sourceP369L1200S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1200S3O0 p w inside
  · subst k
    have same : P369L1200S12O0.box = b := Option.some.inj (sourceP369L1200S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1200S12O0 p w inside
  · subst k
    have same : P369L1212S4O0.box = b := Option.some.inj (sourceP369L1212S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1212S4O0 p w inside
  · subst k
    have same : P369L1212S5O0.box = b := Option.some.inj (sourceP369L1212S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1212S5O0 p w inside
  · subst k
    have same : P369L1241S21O0.box = b := Option.some.inj (sourceP369L1241S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1241S21O0 p w inside
  · subst k
    have same : P369L1241S24O0.box = b := Option.some.inj (sourceP369L1241S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1241S24O0 p w inside
  · subst k
    have same : P369L1241S25O0.box = b := Option.some.inj (sourceP369L1241S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1241S25O0 p w inside
  · subst k
    have same : P369L1241S36O0.box = b := Option.some.inj (sourceP369L1241S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1241S36O0 p w inside
  · subst k
    have same : P369L1241S38O0.box = b := Option.some.inj (sourceP369L1241S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1241S38O0 p w inside
  · subst k
    have same : P369L1245S0O0.box = b := Option.some.inj (sourceP369L1245S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1245S0O0 p w inside
  · subst k
    have same : P369L1245S9O0.box = b := Option.some.inj (sourceP369L1245S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1245S9O0 p w inside
  · subst k
    have same : P369L1246S0O0.box = b := Option.some.inj (sourceP369L1246S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0006.rowP369L1246S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0006
