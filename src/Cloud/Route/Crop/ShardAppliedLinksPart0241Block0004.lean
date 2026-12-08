import Cloud.Route.Crop.AppliedLinksPart0241Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((241,261,3,0),P241L261S3O0.box),((241,264,0,0),P241L264S0O0.box),((241,264,1,0),P241L264S1O0.box),((241,264,4,0),P241L264S4O0.box),((241,264,5,0),P241L264S5O0.box),((241,264,8,0),P241L264S8O0.box),((241,264,9,0),P241L264S9O0.box),((241,264,14,0),P241L264S14O0.box),((241,264,15,0),P241L264S15O0.box),((241,271,0,0),P241L271S0O0.box),((241,271,1,0),P241L271S1O0.box),((241,274,0,0),P241L274S0O0.box),((241,274,1,0),P241L274S1O0.box),((241,274,2,0),P241L274S2O0.box),((241,274,4,0),P241L274S4O0.box),((241,274,6,0),P241L274S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP241L261S3O0 : source (241,261,3,0) = some P241L261S3O0.box := by decide +kernel
theorem sourceP241L264S0O0 : source (241,264,0,0) = some P241L264S0O0.box := by decide +kernel
theorem sourceP241L264S1O0 : source (241,264,1,0) = some P241L264S1O0.box := by decide +kernel
theorem sourceP241L264S4O0 : source (241,264,4,0) = some P241L264S4O0.box := by decide +kernel
theorem sourceP241L264S5O0 : source (241,264,5,0) = some P241L264S5O0.box := by decide +kernel
theorem sourceP241L264S8O0 : source (241,264,8,0) = some P241L264S8O0.box := by decide +kernel
theorem sourceP241L264S9O0 : source (241,264,9,0) = some P241L264S9O0.box := by decide +kernel
theorem sourceP241L264S14O0 : source (241,264,14,0) = some P241L264S14O0.box := by decide +kernel
theorem sourceP241L264S15O0 : source (241,264,15,0) = some P241L264S15O0.box := by decide +kernel
theorem sourceP241L271S0O0 : source (241,271,0,0) = some P241L271S0O0.box := by decide +kernel
theorem sourceP241L271S1O0 : source (241,271,1,0) = some P241L271S1O0.box := by decide +kernel
theorem sourceP241L274S0O0 : source (241,274,0,0) = some P241L274S0O0.box := by decide +kernel
theorem sourceP241L274S1O0 : source (241,274,1,0) = some P241L274S1O0.box := by decide +kernel
theorem sourceP241L274S2O0 : source (241,274,2,0) = some P241L274S2O0.box := by decide +kernel
theorem sourceP241L274S4O0 : source (241,274,4,0) = some P241L274S4O0.box := by decide +kernel
theorem sourceP241L274S6O0 : source (241,274,6,0) = some P241L274S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (241,261,3,0) ∨ k = (241,264,0,0) ∨ k = (241,264,1,0) ∨ k = (241,264,4,0) ∨ k = (241,264,5,0) ∨ k = (241,264,8,0) ∨ k = (241,264,9,0) ∨ k = (241,264,14,0) ∨ k = (241,264,15,0) ∨ k = (241,271,0,0) ∨ k = (241,271,1,0) ∨ k = (241,274,0,0) ∨ k = (241,274,1,0) ∨ k = (241,274,2,0) ∨ k = (241,274,4,0) ∨ k = (241,274,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0241.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P241L261S3O0.box = b := Option.some.inj (sourceP241L261S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L261S3O0 p w inside
  · subst k
    have same : P241L264S0O0.box = b := Option.some.inj (sourceP241L264S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L264S0O0 p w inside
  · subst k
    have same : P241L264S1O0.box = b := Option.some.inj (sourceP241L264S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L264S1O0 p w inside
  · subst k
    have same : P241L264S4O0.box = b := Option.some.inj (sourceP241L264S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L264S4O0 p w inside
  · subst k
    have same : P241L264S5O0.box = b := Option.some.inj (sourceP241L264S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L264S5O0 p w inside
  · subst k
    have same : P241L264S8O0.box = b := Option.some.inj (sourceP241L264S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L264S8O0 p w inside
  · subst k
    have same : P241L264S9O0.box = b := Option.some.inj (sourceP241L264S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L264S9O0 p w inside
  · subst k
    have same : P241L264S14O0.box = b := Option.some.inj (sourceP241L264S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L264S14O0 p w inside
  · subst k
    have same : P241L264S15O0.box = b := Option.some.inj (sourceP241L264S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L264S15O0 p w inside
  · subst k
    have same : P241L271S0O0.box = b := Option.some.inj (sourceP241L271S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L271S0O0 p w inside
  · subst k
    have same : P241L271S1O0.box = b := Option.some.inj (sourceP241L271S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L271S1O0 p w inside
  · subst k
    have same : P241L274S0O0.box = b := Option.some.inj (sourceP241L274S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L274S0O0 p w inside
  · subst k
    have same : P241L274S1O0.box = b := Option.some.inj (sourceP241L274S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L274S1O0 p w inside
  · subst k
    have same : P241L274S2O0.box = b := Option.some.inj (sourceP241L274S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L274S2O0 p w inside
  · subst k
    have same : P241L274S4O0.box = b := Option.some.inj (sourceP241L274S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L274S4O0 p w inside
  · subst k
    have same : P241L274S6O0.box = b := Option.some.inj (sourceP241L274S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0004.rowP241L274S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0004
