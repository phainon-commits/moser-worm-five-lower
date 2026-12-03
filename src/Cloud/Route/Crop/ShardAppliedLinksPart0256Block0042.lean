import Cloud.Route.Crop.AppliedLinksPart0256Block0042
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0042
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,12884,7,0),P256L12884S7O0.box),((256,12884,8,0),P256L12884S8O0.box),((256,12919,14,0),P256L12919S14O0.box),((256,12919,16,0),P256L12919S16O0.box),((256,13016,0,0),P256L13016S0O0.box),((256,13016,1,0),P256L13016S1O0.box),((256,13016,2,0),P256L13016S2O0.box),((256,13016,3,0),P256L13016S3O0.box),((256,13077,0,0),P256L13077S0O0.box),((256,13077,1,0),P256L13077S1O0.box),((256,13077,2,0),P256L13077S2O0.box),((256,13077,3,0),P256L13077S3O0.box),((256,13077,4,0),P256L13077S4O0.box),((256,13081,14,0),P256L13081S14O0.box),((256,13081,15,0),P256L13081S15O0.box),((256,13081,16,0),P256L13081S16O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L12884S7O0 : source (256,12884,7,0) = some P256L12884S7O0.box := by decide +kernel
theorem sourceP256L12884S8O0 : source (256,12884,8,0) = some P256L12884S8O0.box := by decide +kernel
theorem sourceP256L12919S14O0 : source (256,12919,14,0) = some P256L12919S14O0.box := by decide +kernel
theorem sourceP256L12919S16O0 : source (256,12919,16,0) = some P256L12919S16O0.box := by decide +kernel
theorem sourceP256L13016S0O0 : source (256,13016,0,0) = some P256L13016S0O0.box := by decide +kernel
theorem sourceP256L13016S1O0 : source (256,13016,1,0) = some P256L13016S1O0.box := by decide +kernel
theorem sourceP256L13016S2O0 : source (256,13016,2,0) = some P256L13016S2O0.box := by decide +kernel
theorem sourceP256L13016S3O0 : source (256,13016,3,0) = some P256L13016S3O0.box := by decide +kernel
theorem sourceP256L13077S0O0 : source (256,13077,0,0) = some P256L13077S0O0.box := by decide +kernel
theorem sourceP256L13077S1O0 : source (256,13077,1,0) = some P256L13077S1O0.box := by decide +kernel
theorem sourceP256L13077S2O0 : source (256,13077,2,0) = some P256L13077S2O0.box := by decide +kernel
theorem sourceP256L13077S3O0 : source (256,13077,3,0) = some P256L13077S3O0.box := by decide +kernel
theorem sourceP256L13077S4O0 : source (256,13077,4,0) = some P256L13077S4O0.box := by decide +kernel
theorem sourceP256L13081S14O0 : source (256,13081,14,0) = some P256L13081S14O0.box := by decide +kernel
theorem sourceP256L13081S15O0 : source (256,13081,15,0) = some P256L13081S15O0.box := by decide +kernel
theorem sourceP256L13081S16O0 : source (256,13081,16,0) = some P256L13081S16O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,12884,7,0) ∨ k = (256,12884,8,0) ∨ k = (256,12919,14,0) ∨ k = (256,12919,16,0) ∨ k = (256,13016,0,0) ∨ k = (256,13016,1,0) ∨ k = (256,13016,2,0) ∨ k = (256,13016,3,0) ∨ k = (256,13077,0,0) ∨ k = (256,13077,1,0) ∨ k = (256,13077,2,0) ∨ k = (256,13077,3,0) ∨ k = (256,13077,4,0) ∨ k = (256,13081,14,0) ∨ k = (256,13081,15,0) ∨ k = (256,13081,16,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L12884S7O0.box = b := Option.some.inj (sourceP256L12884S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L12884S7O0 p w inside
  · subst k
    have same : P256L12884S8O0.box = b := Option.some.inj (sourceP256L12884S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L12884S8O0 p w inside
  · subst k
    have same : P256L12919S14O0.box = b := Option.some.inj (sourceP256L12919S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L12919S14O0 p w inside
  · subst k
    have same : P256L12919S16O0.box = b := Option.some.inj (sourceP256L12919S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L12919S16O0 p w inside
  · subst k
    have same : P256L13016S0O0.box = b := Option.some.inj (sourceP256L13016S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13016S0O0 p w inside
  · subst k
    have same : P256L13016S1O0.box = b := Option.some.inj (sourceP256L13016S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13016S1O0 p w inside
  · subst k
    have same : P256L13016S2O0.box = b := Option.some.inj (sourceP256L13016S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13016S2O0 p w inside
  · subst k
    have same : P256L13016S3O0.box = b := Option.some.inj (sourceP256L13016S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13016S3O0 p w inside
  · subst k
    have same : P256L13077S0O0.box = b := Option.some.inj (sourceP256L13077S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13077S0O0 p w inside
  · subst k
    have same : P256L13077S1O0.box = b := Option.some.inj (sourceP256L13077S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13077S1O0 p w inside
  · subst k
    have same : P256L13077S2O0.box = b := Option.some.inj (sourceP256L13077S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13077S2O0 p w inside
  · subst k
    have same : P256L13077S3O0.box = b := Option.some.inj (sourceP256L13077S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13077S3O0 p w inside
  · subst k
    have same : P256L13077S4O0.box = b := Option.some.inj (sourceP256L13077S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13077S4O0 p w inside
  · subst k
    have same : P256L13081S14O0.box = b := Option.some.inj (sourceP256L13081S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13081S14O0 p w inside
  · subst k
    have same : P256L13081S15O0.box = b := Option.some.inj (sourceP256L13081S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13081S15O0 p w inside
  · subst k
    have same : P256L13081S16O0.box = b := Option.some.inj (sourceP256L13081S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0042.rowP256L13081S16O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0042
