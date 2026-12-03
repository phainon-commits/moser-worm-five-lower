import Cloud.Route.Crop.AppliedLinksPart0083Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0083Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((83,125,11,0),P83L125S11O0.box),((83,194,0,0),P83L194S0O0.box),((83,194,1,0),P83L194S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP83L125S11O0 : source (83,125,11,0) = some P83L125S11O0.box := by decide +kernel
theorem sourceP83L194S0O0 : source (83,194,0,0) = some P83L194S0O0.box := by decide +kernel
theorem sourceP83L194S1O0 : source (83,194,1,0) = some P83L194S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (83,125,11,0) ∨ k = (83,194,0,0) ∨ k = (83,194,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0083.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2
  · subst k
    have same : P83L125S11O0.box = b := Option.some.inj (sourceP83L125S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0083Block0000.rowP83L125S11O0 p w inside
  · subst k
    have same : P83L194S0O0.box = b := Option.some.inj (sourceP83L194S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0083Block0000.rowP83L194S0O0 p w inside
  · subst k
    have same : P83L194S1O0.box = b := Option.some.inj (sourceP83L194S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0083Block0000.rowP83L194S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0083Block0000
