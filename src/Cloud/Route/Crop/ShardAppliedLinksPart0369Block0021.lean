import Cloud.Route.Crop.AppliedLinksPart0369Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,2921,3,0),P369L2921S3O0.box),((369,2921,4,0),P369L2921S4O0.box),((369,2936,0,0),P369L2936S0O0.box),((369,2943,0,0),P369L2943S0O0.box),((369,2943,2,0),P369L2943S2O0.box),((369,2946,0,0),P369L2946S0O0.box),((369,2946,1,0),P369L2946S1O0.box),((369,2946,4,0),P369L2946S4O0.box),((369,2946,5,0),P369L2946S5O0.box),((369,2946,7,0),P369L2946S7O0.box),((369,2954,0,0),P369L2954S0O0.box),((369,2954,1,0),P369L2954S1O0.box),((369,2954,3,0),P369L2954S3O0.box),((369,2954,4,0),P369L2954S4O0.box),((369,2954,6,0),P369L2954S6O0.box),((369,2954,10,0),P369L2954S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L2921S3O0 : source (369,2921,3,0) = some P369L2921S3O0.box := by decide +kernel
theorem sourceP369L2921S4O0 : source (369,2921,4,0) = some P369L2921S4O0.box := by decide +kernel
theorem sourceP369L2936S0O0 : source (369,2936,0,0) = some P369L2936S0O0.box := by decide +kernel
theorem sourceP369L2943S0O0 : source (369,2943,0,0) = some P369L2943S0O0.box := by decide +kernel
theorem sourceP369L2943S2O0 : source (369,2943,2,0) = some P369L2943S2O0.box := by decide +kernel
theorem sourceP369L2946S0O0 : source (369,2946,0,0) = some P369L2946S0O0.box := by decide +kernel
theorem sourceP369L2946S1O0 : source (369,2946,1,0) = some P369L2946S1O0.box := by decide +kernel
theorem sourceP369L2946S4O0 : source (369,2946,4,0) = some P369L2946S4O0.box := by decide +kernel
theorem sourceP369L2946S5O0 : source (369,2946,5,0) = some P369L2946S5O0.box := by decide +kernel
theorem sourceP369L2946S7O0 : source (369,2946,7,0) = some P369L2946S7O0.box := by decide +kernel
theorem sourceP369L2954S0O0 : source (369,2954,0,0) = some P369L2954S0O0.box := by decide +kernel
theorem sourceP369L2954S1O0 : source (369,2954,1,0) = some P369L2954S1O0.box := by decide +kernel
theorem sourceP369L2954S3O0 : source (369,2954,3,0) = some P369L2954S3O0.box := by decide +kernel
theorem sourceP369L2954S4O0 : source (369,2954,4,0) = some P369L2954S4O0.box := by decide +kernel
theorem sourceP369L2954S6O0 : source (369,2954,6,0) = some P369L2954S6O0.box := by decide +kernel
theorem sourceP369L2954S10O0 : source (369,2954,10,0) = some P369L2954S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,2921,3,0) ∨ k = (369,2921,4,0) ∨ k = (369,2936,0,0) ∨ k = (369,2943,0,0) ∨ k = (369,2943,2,0) ∨ k = (369,2946,0,0) ∨ k = (369,2946,1,0) ∨ k = (369,2946,4,0) ∨ k = (369,2946,5,0) ∨ k = (369,2946,7,0) ∨ k = (369,2954,0,0) ∨ k = (369,2954,1,0) ∨ k = (369,2954,3,0) ∨ k = (369,2954,4,0) ∨ k = (369,2954,6,0) ∨ k = (369,2954,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L2921S3O0.box = b := Option.some.inj (sourceP369L2921S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2921S3O0 p w inside
  · subst k
    have same : P369L2921S4O0.box = b := Option.some.inj (sourceP369L2921S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2921S4O0 p w inside
  · subst k
    have same : P369L2936S0O0.box = b := Option.some.inj (sourceP369L2936S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2936S0O0 p w inside
  · subst k
    have same : P369L2943S0O0.box = b := Option.some.inj (sourceP369L2943S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2943S0O0 p w inside
  · subst k
    have same : P369L2943S2O0.box = b := Option.some.inj (sourceP369L2943S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2943S2O0 p w inside
  · subst k
    have same : P369L2946S0O0.box = b := Option.some.inj (sourceP369L2946S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2946S0O0 p w inside
  · subst k
    have same : P369L2946S1O0.box = b := Option.some.inj (sourceP369L2946S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2946S1O0 p w inside
  · subst k
    have same : P369L2946S4O0.box = b := Option.some.inj (sourceP369L2946S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2946S4O0 p w inside
  · subst k
    have same : P369L2946S5O0.box = b := Option.some.inj (sourceP369L2946S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2946S5O0 p w inside
  · subst k
    have same : P369L2946S7O0.box = b := Option.some.inj (sourceP369L2946S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2946S7O0 p w inside
  · subst k
    have same : P369L2954S0O0.box = b := Option.some.inj (sourceP369L2954S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2954S0O0 p w inside
  · subst k
    have same : P369L2954S1O0.box = b := Option.some.inj (sourceP369L2954S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2954S1O0 p w inside
  · subst k
    have same : P369L2954S3O0.box = b := Option.some.inj (sourceP369L2954S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2954S3O0 p w inside
  · subst k
    have same : P369L2954S4O0.box = b := Option.some.inj (sourceP369L2954S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2954S4O0 p w inside
  · subst k
    have same : P369L2954S6O0.box = b := Option.some.inj (sourceP369L2954S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2954S6O0 p w inside
  · subst k
    have same : P369L2954S10O0.box = b := Option.some.inj (sourceP369L2954S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0021.rowP369L2954S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0021
