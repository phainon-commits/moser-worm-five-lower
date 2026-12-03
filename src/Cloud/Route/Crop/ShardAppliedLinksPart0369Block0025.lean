import Cloud.Route.Crop.AppliedLinksPart0369Block0025
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,3535,5,0),P369L3535S5O0.box),((369,3535,8,0),P369L3535S8O0.box),((369,3535,9,0),P369L3535S9O0.box),((369,3535,10,0),P369L3535S10O0.box),((369,3542,1,0),P369L3542S1O0.box),((369,3542,2,0),P369L3542S2O0.box),((369,3542,3,0),P369L3542S3O0.box),((369,3549,0,0),P369L3549S0O0.box),((369,3549,1,0),P369L3549S1O0.box),((369,3570,0,0),P369L3570S0O0.box),((369,3570,1,0),P369L3570S1O0.box),((369,3578,0,0),P369L3578S0O0.box),((369,3578,1,0),P369L3578S1O0.box),((369,3624,0,0),P369L3624S0O0.box),((369,3624,1,0),P369L3624S1O0.box),((369,3624,5,0),P369L3624S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L3535S5O0 : source (369,3535,5,0) = some P369L3535S5O0.box := by decide +kernel
theorem sourceP369L3535S8O0 : source (369,3535,8,0) = some P369L3535S8O0.box := by decide +kernel
theorem sourceP369L3535S9O0 : source (369,3535,9,0) = some P369L3535S9O0.box := by decide +kernel
theorem sourceP369L3535S10O0 : source (369,3535,10,0) = some P369L3535S10O0.box := by decide +kernel
theorem sourceP369L3542S1O0 : source (369,3542,1,0) = some P369L3542S1O0.box := by decide +kernel
theorem sourceP369L3542S2O0 : source (369,3542,2,0) = some P369L3542S2O0.box := by decide +kernel
theorem sourceP369L3542S3O0 : source (369,3542,3,0) = some P369L3542S3O0.box := by decide +kernel
theorem sourceP369L3549S0O0 : source (369,3549,0,0) = some P369L3549S0O0.box := by decide +kernel
theorem sourceP369L3549S1O0 : source (369,3549,1,0) = some P369L3549S1O0.box := by decide +kernel
theorem sourceP369L3570S0O0 : source (369,3570,0,0) = some P369L3570S0O0.box := by decide +kernel
theorem sourceP369L3570S1O0 : source (369,3570,1,0) = some P369L3570S1O0.box := by decide +kernel
theorem sourceP369L3578S0O0 : source (369,3578,0,0) = some P369L3578S0O0.box := by decide +kernel
theorem sourceP369L3578S1O0 : source (369,3578,1,0) = some P369L3578S1O0.box := by decide +kernel
theorem sourceP369L3624S0O0 : source (369,3624,0,0) = some P369L3624S0O0.box := by decide +kernel
theorem sourceP369L3624S1O0 : source (369,3624,1,0) = some P369L3624S1O0.box := by decide +kernel
theorem sourceP369L3624S5O0 : source (369,3624,5,0) = some P369L3624S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,3535,5,0) ∨ k = (369,3535,8,0) ∨ k = (369,3535,9,0) ∨ k = (369,3535,10,0) ∨ k = (369,3542,1,0) ∨ k = (369,3542,2,0) ∨ k = (369,3542,3,0) ∨ k = (369,3549,0,0) ∨ k = (369,3549,1,0) ∨ k = (369,3570,0,0) ∨ k = (369,3570,1,0) ∨ k = (369,3578,0,0) ∨ k = (369,3578,1,0) ∨ k = (369,3624,0,0) ∨ k = (369,3624,1,0) ∨ k = (369,3624,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L3535S5O0.box = b := Option.some.inj (sourceP369L3535S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3535S5O0 p w inside
  · subst k
    have same : P369L3535S8O0.box = b := Option.some.inj (sourceP369L3535S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3535S8O0 p w inside
  · subst k
    have same : P369L3535S9O0.box = b := Option.some.inj (sourceP369L3535S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3535S9O0 p w inside
  · subst k
    have same : P369L3535S10O0.box = b := Option.some.inj (sourceP369L3535S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3535S10O0 p w inside
  · subst k
    have same : P369L3542S1O0.box = b := Option.some.inj (sourceP369L3542S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3542S1O0 p w inside
  · subst k
    have same : P369L3542S2O0.box = b := Option.some.inj (sourceP369L3542S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3542S2O0 p w inside
  · subst k
    have same : P369L3542S3O0.box = b := Option.some.inj (sourceP369L3542S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3542S3O0 p w inside
  · subst k
    have same : P369L3549S0O0.box = b := Option.some.inj (sourceP369L3549S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3549S0O0 p w inside
  · subst k
    have same : P369L3549S1O0.box = b := Option.some.inj (sourceP369L3549S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3549S1O0 p w inside
  · subst k
    have same : P369L3570S0O0.box = b := Option.some.inj (sourceP369L3570S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3570S0O0 p w inside
  · subst k
    have same : P369L3570S1O0.box = b := Option.some.inj (sourceP369L3570S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3570S1O0 p w inside
  · subst k
    have same : P369L3578S0O0.box = b := Option.some.inj (sourceP369L3578S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3578S0O0 p w inside
  · subst k
    have same : P369L3578S1O0.box = b := Option.some.inj (sourceP369L3578S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3578S1O0 p w inside
  · subst k
    have same : P369L3624S0O0.box = b := Option.some.inj (sourceP369L3624S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3624S0O0 p w inside
  · subst k
    have same : P369L3624S1O0.box = b := Option.some.inj (sourceP369L3624S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3624S1O0 p w inside
  · subst k
    have same : P369L3624S5O0.box = b := Option.some.inj (sourceP369L3624S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0025.rowP369L3624S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0025
