import Cloud.Route.Crop.AppliedLinksPart0778Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0778Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((778,419,0,0),P778L419S0O0.box),((778,471,0,0),P778L471S0O0.box),((778,471,1,0),P778L471S1O0.box),((778,471,2,0),P778L471S2O0.box),((778,471,3,0),P778L471S3O0.box),((778,471,4,0),P778L471S4O0.box),((778,471,5,0),P778L471S5O0.box),((778,471,6,0),P778L471S6O0.box),((778,471,7,0),P778L471S7O0.box),((778,471,10,0),P778L471S10O0.box),((778,477,0,0),P778L477S0O0.box),((778,477,1,0),P778L477S1O0.box),((778,477,2,0),P778L477S2O0.box),((778,477,3,0),P778L477S3O0.box),((778,477,4,0),P778L477S4O0.box),((778,477,5,0),P778L477S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP778L419S0O0 : source (778,419,0,0) = some P778L419S0O0.box := by decide +kernel
theorem sourceP778L471S0O0 : source (778,471,0,0) = some P778L471S0O0.box := by decide +kernel
theorem sourceP778L471S1O0 : source (778,471,1,0) = some P778L471S1O0.box := by decide +kernel
theorem sourceP778L471S2O0 : source (778,471,2,0) = some P778L471S2O0.box := by decide +kernel
theorem sourceP778L471S3O0 : source (778,471,3,0) = some P778L471S3O0.box := by decide +kernel
theorem sourceP778L471S4O0 : source (778,471,4,0) = some P778L471S4O0.box := by decide +kernel
theorem sourceP778L471S5O0 : source (778,471,5,0) = some P778L471S5O0.box := by decide +kernel
theorem sourceP778L471S6O0 : source (778,471,6,0) = some P778L471S6O0.box := by decide +kernel
theorem sourceP778L471S7O0 : source (778,471,7,0) = some P778L471S7O0.box := by decide +kernel
theorem sourceP778L471S10O0 : source (778,471,10,0) = some P778L471S10O0.box := by decide +kernel
theorem sourceP778L477S0O0 : source (778,477,0,0) = some P778L477S0O0.box := by decide +kernel
theorem sourceP778L477S1O0 : source (778,477,1,0) = some P778L477S1O0.box := by decide +kernel
theorem sourceP778L477S2O0 : source (778,477,2,0) = some P778L477S2O0.box := by decide +kernel
theorem sourceP778L477S3O0 : source (778,477,3,0) = some P778L477S3O0.box := by decide +kernel
theorem sourceP778L477S4O0 : source (778,477,4,0) = some P778L477S4O0.box := by decide +kernel
theorem sourceP778L477S5O0 : source (778,477,5,0) = some P778L477S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (778,419,0,0) ∨ k = (778,471,0,0) ∨ k = (778,471,1,0) ∨ k = (778,471,2,0) ∨ k = (778,471,3,0) ∨ k = (778,471,4,0) ∨ k = (778,471,5,0) ∨ k = (778,471,6,0) ∨ k = (778,471,7,0) ∨ k = (778,471,10,0) ∨ k = (778,477,0,0) ∨ k = (778,477,1,0) ∨ k = (778,477,2,0) ∨ k = (778,477,3,0) ∨ k = (778,477,4,0) ∨ k = (778,477,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0778.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P778L419S0O0.box = b := Option.some.inj (sourceP778L419S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L419S0O0 p w inside
  · subst k
    have same : P778L471S0O0.box = b := Option.some.inj (sourceP778L471S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L471S0O0 p w inside
  · subst k
    have same : P778L471S1O0.box = b := Option.some.inj (sourceP778L471S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L471S1O0 p w inside
  · subst k
    have same : P778L471S2O0.box = b := Option.some.inj (sourceP778L471S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L471S2O0 p w inside
  · subst k
    have same : P778L471S3O0.box = b := Option.some.inj (sourceP778L471S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L471S3O0 p w inside
  · subst k
    have same : P778L471S4O0.box = b := Option.some.inj (sourceP778L471S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L471S4O0 p w inside
  · subst k
    have same : P778L471S5O0.box = b := Option.some.inj (sourceP778L471S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L471S5O0 p w inside
  · subst k
    have same : P778L471S6O0.box = b := Option.some.inj (sourceP778L471S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L471S6O0 p w inside
  · subst k
    have same : P778L471S7O0.box = b := Option.some.inj (sourceP778L471S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L471S7O0 p w inside
  · subst k
    have same : P778L471S10O0.box = b := Option.some.inj (sourceP778L471S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L471S10O0 p w inside
  · subst k
    have same : P778L477S0O0.box = b := Option.some.inj (sourceP778L477S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L477S0O0 p w inside
  · subst k
    have same : P778L477S1O0.box = b := Option.some.inj (sourceP778L477S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L477S1O0 p w inside
  · subst k
    have same : P778L477S2O0.box = b := Option.some.inj (sourceP778L477S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L477S2O0 p w inside
  · subst k
    have same : P778L477S3O0.box = b := Option.some.inj (sourceP778L477S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L477S3O0 p w inside
  · subst k
    have same : P778L477S4O0.box = b := Option.some.inj (sourceP778L477S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L477S4O0 p w inside
  · subst k
    have same : P778L477S5O0.box = b := Option.some.inj (sourceP778L477S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0778Block0001.rowP778L477S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0778Block0001
