import Cloud.Route.Crop.AppliedLinksPart0273Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0273Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((273,80,0,0),P273L80S0O0.box),((273,80,1,0),P273L80S1O0.box),((273,80,2,0),P273L80S2O0.box),((273,88,1,0),P273L88S1O0.box),((273,88,6,0),P273L88S6O0.box),((273,88,7,0),P273L88S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP273L80S0O0 : source (273,80,0,0) = some P273L80S0O0.box := by decide +kernel
theorem sourceP273L80S1O0 : source (273,80,1,0) = some P273L80S1O0.box := by decide +kernel
theorem sourceP273L80S2O0 : source (273,80,2,0) = some P273L80S2O0.box := by decide +kernel
theorem sourceP273L88S1O0 : source (273,88,1,0) = some P273L88S1O0.box := by decide +kernel
theorem sourceP273L88S6O0 : source (273,88,6,0) = some P273L88S6O0.box := by decide +kernel
theorem sourceP273L88S7O0 : source (273,88,7,0) = some P273L88S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (273,80,0,0) ∨ k = (273,80,1,0) ∨ k = (273,80,2,0) ∨ k = (273,88,1,0) ∨ k = (273,88,6,0) ∨ k = (273,88,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0273.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5
  · subst k
    have same : P273L80S0O0.box = b := Option.some.inj (sourceP273L80S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0273Block0000.rowP273L80S0O0 p w inside
  · subst k
    have same : P273L80S1O0.box = b := Option.some.inj (sourceP273L80S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0273Block0000.rowP273L80S1O0 p w inside
  · subst k
    have same : P273L80S2O0.box = b := Option.some.inj (sourceP273L80S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0273Block0000.rowP273L80S2O0 p w inside
  · subst k
    have same : P273L88S1O0.box = b := Option.some.inj (sourceP273L88S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0273Block0000.rowP273L88S1O0 p w inside
  · subst k
    have same : P273L88S6O0.box = b := Option.some.inj (sourceP273L88S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0273Block0000.rowP273L88S6O0 p w inside
  · subst k
    have same : P273L88S7O0.box = b := Option.some.inj (sourceP273L88S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0273Block0000.rowP273L88S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0273Block0000
