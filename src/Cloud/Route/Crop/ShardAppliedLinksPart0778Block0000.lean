import Cloud.Route.Crop.AppliedLinksPart0778Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0778Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((778,291,0,0),P778L291S0O0.box),((778,291,1,0),P778L291S1O0.box),((778,291,2,0),P778L291S2O0.box),((778,291,3,0),P778L291S3O0.box),((778,291,4,0),P778L291S4O0.box),((778,291,5,0),P778L291S5O0.box),((778,291,6,0),P778L291S6O0.box),((778,291,7,0),P778L291S7O0.box),((778,291,8,0),P778L291S8O0.box),((778,330,1,0),P778L330S1O0.box),((778,330,2,0),P778L330S2O0.box),((778,408,0,0),P778L408S0O0.box),((778,408,1,0),P778L408S1O0.box),((778,408,4,0),P778L408S4O0.box),((778,408,5,0),P778L408S5O0.box),((778,408,10,0),P778L408S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP778L291S0O0 : source (778,291,0,0) = some P778L291S0O0.box := by decide +kernel
theorem sourceP778L291S1O0 : source (778,291,1,0) = some P778L291S1O0.box := by decide +kernel
theorem sourceP778L291S2O0 : source (778,291,2,0) = some P778L291S2O0.box := by decide +kernel
theorem sourceP778L291S3O0 : source (778,291,3,0) = some P778L291S3O0.box := by decide +kernel
theorem sourceP778L291S4O0 : source (778,291,4,0) = some P778L291S4O0.box := by decide +kernel
theorem sourceP778L291S5O0 : source (778,291,5,0) = some P778L291S5O0.box := by decide +kernel
theorem sourceP778L291S6O0 : source (778,291,6,0) = some P778L291S6O0.box := by decide +kernel
theorem sourceP778L291S7O0 : source (778,291,7,0) = some P778L291S7O0.box := by decide +kernel
theorem sourceP778L291S8O0 : source (778,291,8,0) = some P778L291S8O0.box := by decide +kernel
theorem sourceP778L330S1O0 : source (778,330,1,0) = some P778L330S1O0.box := by decide +kernel
theorem sourceP778L330S2O0 : source (778,330,2,0) = some P778L330S2O0.box := by decide +kernel
theorem sourceP778L408S0O0 : source (778,408,0,0) = some P778L408S0O0.box := by decide +kernel
theorem sourceP778L408S1O0 : source (778,408,1,0) = some P778L408S1O0.box := by decide +kernel
theorem sourceP778L408S4O0 : source (778,408,4,0) = some P778L408S4O0.box := by decide +kernel
theorem sourceP778L408S5O0 : source (778,408,5,0) = some P778L408S5O0.box := by decide +kernel
theorem sourceP778L408S10O0 : source (778,408,10,0) = some P778L408S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (778,291,0,0) ∨ k = (778,291,1,0) ∨ k = (778,291,2,0) ∨ k = (778,291,3,0) ∨ k = (778,291,4,0) ∨ k = (778,291,5,0) ∨ k = (778,291,6,0) ∨ k = (778,291,7,0) ∨ k = (778,291,8,0) ∨ k = (778,330,1,0) ∨ k = (778,330,2,0) ∨ k = (778,408,0,0) ∨ k = (778,408,1,0) ∨ k = (778,408,4,0) ∨ k = (778,408,5,0) ∨ k = (778,408,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0778.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P778L291S0O0.box = b := Option.some.inj (sourceP778L291S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L291S0O0 p w inside
  · subst k
    have same : P778L291S1O0.box = b := Option.some.inj (sourceP778L291S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L291S1O0 p w inside
  · subst k
    have same : P778L291S2O0.box = b := Option.some.inj (sourceP778L291S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L291S2O0 p w inside
  · subst k
    have same : P778L291S3O0.box = b := Option.some.inj (sourceP778L291S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L291S3O0 p w inside
  · subst k
    have same : P778L291S4O0.box = b := Option.some.inj (sourceP778L291S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L291S4O0 p w inside
  · subst k
    have same : P778L291S5O0.box = b := Option.some.inj (sourceP778L291S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L291S5O0 p w inside
  · subst k
    have same : P778L291S6O0.box = b := Option.some.inj (sourceP778L291S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L291S6O0 p w inside
  · subst k
    have same : P778L291S7O0.box = b := Option.some.inj (sourceP778L291S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L291S7O0 p w inside
  · subst k
    have same : P778L291S8O0.box = b := Option.some.inj (sourceP778L291S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L291S8O0 p w inside
  · subst k
    have same : P778L330S1O0.box = b := Option.some.inj (sourceP778L330S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L330S1O0 p w inside
  · subst k
    have same : P778L330S2O0.box = b := Option.some.inj (sourceP778L330S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L330S2O0 p w inside
  · subst k
    have same : P778L408S0O0.box = b := Option.some.inj (sourceP778L408S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L408S0O0 p w inside
  · subst k
    have same : P778L408S1O0.box = b := Option.some.inj (sourceP778L408S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L408S1O0 p w inside
  · subst k
    have same : P778L408S4O0.box = b := Option.some.inj (sourceP778L408S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L408S4O0 p w inside
  · subst k
    have same : P778L408S5O0.box = b := Option.some.inj (sourceP778L408S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L408S5O0 p w inside
  · subst k
    have same : P778L408S10O0.box = b := Option.some.inj (sourceP778L408S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0000.rowP778L408S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0778Block0000
