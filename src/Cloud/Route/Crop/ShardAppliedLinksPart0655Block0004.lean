import Cloud.Route.Crop.AppliedLinksPart0655Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0655Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((655,3908,5,0),P655L3908S5O0.box),((655,3936,0,0),P655L3936S0O0.box),((655,3936,7,0),P655L3936S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP655L3908S5O0 : source (655,3908,5,0) = some P655L3908S5O0.box := by decide +kernel
theorem sourceP655L3936S0O0 : source (655,3936,0,0) = some P655L3936S0O0.box := by decide +kernel
theorem sourceP655L3936S7O0 : source (655,3936,7,0) = some P655L3936S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (655,3908,5,0) ∨ k = (655,3936,0,0) ∨ k = (655,3936,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0655.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2
  · subst k
    have same : P655L3908S5O0.box = b := Option.some.inj (sourceP655L3908S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0004.rowP655L3908S5O0 p w inside
  · subst k
    have same : P655L3936S0O0.box = b := Option.some.inj (sourceP655L3936S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0004.rowP655L3936S0O0 p w inside
  · subst k
    have same : P655L3936S7O0.box = b := Option.some.inj (sourceP655L3936S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0004.rowP655L3936S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0655Block0004
