import Cloud.Route.Crop.AppliedLinksPart0398Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0398Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((398,200,0,0),P398L200S0O0.box),((398,417,0,0),P398L417S0O0.box),((398,417,1,0),P398L417S1O0.box),((398,417,2,0),P398L417S2O0.box),((398,618,7,0),P398L618S7O0.box),((398,618,8,0),P398L618S8O0.box),((398,669,0,0),P398L669S0O0.box),((398,669,3,0),P398L669S3O0.box),((398,669,4,0),P398L669S4O0.box),((398,669,8,0),P398L669S8O0.box),((398,669,10,0),P398L669S10O0.box),((398,669,11,0),P398L669S11O0.box),((398,669,12,0),P398L669S12O0.box),((398,716,0,0),P398L716S0O0.box),((398,716,1,0),P398L716S1O0.box),((398,732,0,0),P398L732S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP398L200S0O0 : source (398,200,0,0) = some P398L200S0O0.box := by decide +kernel
theorem sourceP398L417S0O0 : source (398,417,0,0) = some P398L417S0O0.box := by decide +kernel
theorem sourceP398L417S1O0 : source (398,417,1,0) = some P398L417S1O0.box := by decide +kernel
theorem sourceP398L417S2O0 : source (398,417,2,0) = some P398L417S2O0.box := by decide +kernel
theorem sourceP398L618S7O0 : source (398,618,7,0) = some P398L618S7O0.box := by decide +kernel
theorem sourceP398L618S8O0 : source (398,618,8,0) = some P398L618S8O0.box := by decide +kernel
theorem sourceP398L669S0O0 : source (398,669,0,0) = some P398L669S0O0.box := by decide +kernel
theorem sourceP398L669S3O0 : source (398,669,3,0) = some P398L669S3O0.box := by decide +kernel
theorem sourceP398L669S4O0 : source (398,669,4,0) = some P398L669S4O0.box := by decide +kernel
theorem sourceP398L669S8O0 : source (398,669,8,0) = some P398L669S8O0.box := by decide +kernel
theorem sourceP398L669S10O0 : source (398,669,10,0) = some P398L669S10O0.box := by decide +kernel
theorem sourceP398L669S11O0 : source (398,669,11,0) = some P398L669S11O0.box := by decide +kernel
theorem sourceP398L669S12O0 : source (398,669,12,0) = some P398L669S12O0.box := by decide +kernel
theorem sourceP398L716S0O0 : source (398,716,0,0) = some P398L716S0O0.box := by decide +kernel
theorem sourceP398L716S1O0 : source (398,716,1,0) = some P398L716S1O0.box := by decide +kernel
theorem sourceP398L732S0O0 : source (398,732,0,0) = some P398L732S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (398,200,0,0) ∨ k = (398,417,0,0) ∨ k = (398,417,1,0) ∨ k = (398,417,2,0) ∨ k = (398,618,7,0) ∨ k = (398,618,8,0) ∨ k = (398,669,0,0) ∨ k = (398,669,3,0) ∨ k = (398,669,4,0) ∨ k = (398,669,8,0) ∨ k = (398,669,10,0) ∨ k = (398,669,11,0) ∨ k = (398,669,12,0) ∨ k = (398,716,0,0) ∨ k = (398,716,1,0) ∨ k = (398,732,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0398.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P398L200S0O0.box = b := Option.some.inj (sourceP398L200S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L200S0O0 p w inside
  · subst k
    have same : P398L417S0O0.box = b := Option.some.inj (sourceP398L417S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L417S0O0 p w inside
  · subst k
    have same : P398L417S1O0.box = b := Option.some.inj (sourceP398L417S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L417S1O0 p w inside
  · subst k
    have same : P398L417S2O0.box = b := Option.some.inj (sourceP398L417S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L417S2O0 p w inside
  · subst k
    have same : P398L618S7O0.box = b := Option.some.inj (sourceP398L618S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L618S7O0 p w inside
  · subst k
    have same : P398L618S8O0.box = b := Option.some.inj (sourceP398L618S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L618S8O0 p w inside
  · subst k
    have same : P398L669S0O0.box = b := Option.some.inj (sourceP398L669S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L669S0O0 p w inside
  · subst k
    have same : P398L669S3O0.box = b := Option.some.inj (sourceP398L669S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L669S3O0 p w inside
  · subst k
    have same : P398L669S4O0.box = b := Option.some.inj (sourceP398L669S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L669S4O0 p w inside
  · subst k
    have same : P398L669S8O0.box = b := Option.some.inj (sourceP398L669S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L669S8O0 p w inside
  · subst k
    have same : P398L669S10O0.box = b := Option.some.inj (sourceP398L669S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L669S10O0 p w inside
  · subst k
    have same : P398L669S11O0.box = b := Option.some.inj (sourceP398L669S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L669S11O0 p w inside
  · subst k
    have same : P398L669S12O0.box = b := Option.some.inj (sourceP398L669S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L669S12O0 p w inside
  · subst k
    have same : P398L716S0O0.box = b := Option.some.inj (sourceP398L716S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L716S0O0 p w inside
  · subst k
    have same : P398L716S1O0.box = b := Option.some.inj (sourceP398L716S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L716S1O0 p w inside
  · subst k
    have same : P398L732S0O0.box = b := Option.some.inj (sourceP398L732S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0000.rowP398L732S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0398Block0000
