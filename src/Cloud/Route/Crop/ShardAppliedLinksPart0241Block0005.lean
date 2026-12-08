import Cloud.Route.Crop.AppliedLinksPart0241Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((241,282,0,0),P241L282S0O0.box),((241,282,1,0),P241L282S1O0.box),((241,282,2,0),P241L282S2O0.box),((241,282,5,0),P241L282S5O0.box),((241,282,8,0),P241L282S8O0.box),((241,282,9,0),P241L282S9O0.box),((241,307,0,0),P241L307S0O0.box),((241,307,1,0),P241L307S1O0.box),((241,307,2,0),P241L307S2O0.box),((241,326,2,0),P241L326S2O0.box),((241,326,3,0),P241L326S3O0.box),((241,326,5,0),P241L326S5O0.box),((241,340,0,0),P241L340S0O0.box),((241,340,1,0),P241L340S1O0.box),((241,340,2,0),P241L340S2O0.box),((241,340,6,0),P241L340S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP241L282S0O0 : source (241,282,0,0) = some P241L282S0O0.box := by decide +kernel
theorem sourceP241L282S1O0 : source (241,282,1,0) = some P241L282S1O0.box := by decide +kernel
theorem sourceP241L282S2O0 : source (241,282,2,0) = some P241L282S2O0.box := by decide +kernel
theorem sourceP241L282S5O0 : source (241,282,5,0) = some P241L282S5O0.box := by decide +kernel
theorem sourceP241L282S8O0 : source (241,282,8,0) = some P241L282S8O0.box := by decide +kernel
theorem sourceP241L282S9O0 : source (241,282,9,0) = some P241L282S9O0.box := by decide +kernel
theorem sourceP241L307S0O0 : source (241,307,0,0) = some P241L307S0O0.box := by decide +kernel
theorem sourceP241L307S1O0 : source (241,307,1,0) = some P241L307S1O0.box := by decide +kernel
theorem sourceP241L307S2O0 : source (241,307,2,0) = some P241L307S2O0.box := by decide +kernel
theorem sourceP241L326S2O0 : source (241,326,2,0) = some P241L326S2O0.box := by decide +kernel
theorem sourceP241L326S3O0 : source (241,326,3,0) = some P241L326S3O0.box := by decide +kernel
theorem sourceP241L326S5O0 : source (241,326,5,0) = some P241L326S5O0.box := by decide +kernel
theorem sourceP241L340S0O0 : source (241,340,0,0) = some P241L340S0O0.box := by decide +kernel
theorem sourceP241L340S1O0 : source (241,340,1,0) = some P241L340S1O0.box := by decide +kernel
theorem sourceP241L340S2O0 : source (241,340,2,0) = some P241L340S2O0.box := by decide +kernel
theorem sourceP241L340S6O0 : source (241,340,6,0) = some P241L340S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (241,282,0,0) ∨ k = (241,282,1,0) ∨ k = (241,282,2,0) ∨ k = (241,282,5,0) ∨ k = (241,282,8,0) ∨ k = (241,282,9,0) ∨ k = (241,307,0,0) ∨ k = (241,307,1,0) ∨ k = (241,307,2,0) ∨ k = (241,326,2,0) ∨ k = (241,326,3,0) ∨ k = (241,326,5,0) ∨ k = (241,340,0,0) ∨ k = (241,340,1,0) ∨ k = (241,340,2,0) ∨ k = (241,340,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0241.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P241L282S0O0.box = b := Option.some.inj (sourceP241L282S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L282S0O0 p w inside
  · subst k
    have same : P241L282S1O0.box = b := Option.some.inj (sourceP241L282S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L282S1O0 p w inside
  · subst k
    have same : P241L282S2O0.box = b := Option.some.inj (sourceP241L282S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L282S2O0 p w inside
  · subst k
    have same : P241L282S5O0.box = b := Option.some.inj (sourceP241L282S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L282S5O0 p w inside
  · subst k
    have same : P241L282S8O0.box = b := Option.some.inj (sourceP241L282S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L282S8O0 p w inside
  · subst k
    have same : P241L282S9O0.box = b := Option.some.inj (sourceP241L282S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L282S9O0 p w inside
  · subst k
    have same : P241L307S0O0.box = b := Option.some.inj (sourceP241L307S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L307S0O0 p w inside
  · subst k
    have same : P241L307S1O0.box = b := Option.some.inj (sourceP241L307S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L307S1O0 p w inside
  · subst k
    have same : P241L307S2O0.box = b := Option.some.inj (sourceP241L307S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L307S2O0 p w inside
  · subst k
    have same : P241L326S2O0.box = b := Option.some.inj (sourceP241L326S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L326S2O0 p w inside
  · subst k
    have same : P241L326S3O0.box = b := Option.some.inj (sourceP241L326S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L326S3O0 p w inside
  · subst k
    have same : P241L326S5O0.box = b := Option.some.inj (sourceP241L326S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L326S5O0 p w inside
  · subst k
    have same : P241L340S0O0.box = b := Option.some.inj (sourceP241L340S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L340S0O0 p w inside
  · subst k
    have same : P241L340S1O0.box = b := Option.some.inj (sourceP241L340S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L340S1O0 p w inside
  · subst k
    have same : P241L340S2O0.box = b := Option.some.inj (sourceP241L340S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L340S2O0 p w inside
  · subst k
    have same : P241L340S6O0.box = b := Option.some.inj (sourceP241L340S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0005.rowP241L340S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0005
