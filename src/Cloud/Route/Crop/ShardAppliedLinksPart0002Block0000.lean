import Cloud.Route.Crop.AppliedLinksPart0002Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((2,198,0,0),P2L198S0O0.box),((2,198,1,0),P2L198S1O0.box),((2,198,2,0),P2L198S2O0.box),((2,210,0,0),P2L210S0O0.box),((2,210,1,0),P2L210S1O0.box),((2,210,2,0),P2L210S2O0.box),((2,312,0,0),P2L312S0O0.box),((2,312,1,0),P2L312S1O0.box),((2,312,2,0),P2L312S2O0.box),((2,312,3,0),P2L312S3O0.box),((2,314,0,0),P2L314S0O0.box),((2,314,1,0),P2L314S1O0.box),((2,314,2,0),P2L314S2O0.box),((2,376,0,0),P2L376S0O0.box),((2,376,1,0),P2L376S1O0.box),((2,377,1,0),P2L377S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP2L198S0O0 : source (2,198,0,0) = some P2L198S0O0.box := by decide +kernel
theorem sourceP2L198S1O0 : source (2,198,1,0) = some P2L198S1O0.box := by decide +kernel
theorem sourceP2L198S2O0 : source (2,198,2,0) = some P2L198S2O0.box := by decide +kernel
theorem sourceP2L210S0O0 : source (2,210,0,0) = some P2L210S0O0.box := by decide +kernel
theorem sourceP2L210S1O0 : source (2,210,1,0) = some P2L210S1O0.box := by decide +kernel
theorem sourceP2L210S2O0 : source (2,210,2,0) = some P2L210S2O0.box := by decide +kernel
theorem sourceP2L312S0O0 : source (2,312,0,0) = some P2L312S0O0.box := by decide +kernel
theorem sourceP2L312S1O0 : source (2,312,1,0) = some P2L312S1O0.box := by decide +kernel
theorem sourceP2L312S2O0 : source (2,312,2,0) = some P2L312S2O0.box := by decide +kernel
theorem sourceP2L312S3O0 : source (2,312,3,0) = some P2L312S3O0.box := by decide +kernel
theorem sourceP2L314S0O0 : source (2,314,0,0) = some P2L314S0O0.box := by decide +kernel
theorem sourceP2L314S1O0 : source (2,314,1,0) = some P2L314S1O0.box := by decide +kernel
theorem sourceP2L314S2O0 : source (2,314,2,0) = some P2L314S2O0.box := by decide +kernel
theorem sourceP2L376S0O0 : source (2,376,0,0) = some P2L376S0O0.box := by decide +kernel
theorem sourceP2L376S1O0 : source (2,376,1,0) = some P2L376S1O0.box := by decide +kernel
theorem sourceP2L377S1O0 : source (2,377,1,0) = some P2L377S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (2,198,0,0) ∨ k = (2,198,1,0) ∨ k = (2,198,2,0) ∨ k = (2,210,0,0) ∨ k = (2,210,1,0) ∨ k = (2,210,2,0) ∨ k = (2,312,0,0) ∨ k = (2,312,1,0) ∨ k = (2,312,2,0) ∨ k = (2,312,3,0) ∨ k = (2,314,0,0) ∨ k = (2,314,1,0) ∨ k = (2,314,2,0) ∨ k = (2,376,0,0) ∨ k = (2,376,1,0) ∨ k = (2,377,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0002.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P2L198S0O0.box = b := Option.some.inj (sourceP2L198S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L198S0O0 p w inside
  · subst k
    have same : P2L198S1O0.box = b := Option.some.inj (sourceP2L198S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L198S1O0 p w inside
  · subst k
    have same : P2L198S2O0.box = b := Option.some.inj (sourceP2L198S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L198S2O0 p w inside
  · subst k
    have same : P2L210S0O0.box = b := Option.some.inj (sourceP2L210S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L210S0O0 p w inside
  · subst k
    have same : P2L210S1O0.box = b := Option.some.inj (sourceP2L210S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L210S1O0 p w inside
  · subst k
    have same : P2L210S2O0.box = b := Option.some.inj (sourceP2L210S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L210S2O0 p w inside
  · subst k
    have same : P2L312S0O0.box = b := Option.some.inj (sourceP2L312S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L312S0O0 p w inside
  · subst k
    have same : P2L312S1O0.box = b := Option.some.inj (sourceP2L312S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L312S1O0 p w inside
  · subst k
    have same : P2L312S2O0.box = b := Option.some.inj (sourceP2L312S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L312S2O0 p w inside
  · subst k
    have same : P2L312S3O0.box = b := Option.some.inj (sourceP2L312S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L312S3O0 p w inside
  · subst k
    have same : P2L314S0O0.box = b := Option.some.inj (sourceP2L314S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L314S0O0 p w inside
  · subst k
    have same : P2L314S1O0.box = b := Option.some.inj (sourceP2L314S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L314S1O0 p w inside
  · subst k
    have same : P2L314S2O0.box = b := Option.some.inj (sourceP2L314S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L314S2O0 p w inside
  · subst k
    have same : P2L376S0O0.box = b := Option.some.inj (sourceP2L376S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L376S0O0 p w inside
  · subst k
    have same : P2L376S1O0.box = b := Option.some.inj (sourceP2L376S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L376S1O0 p w inside
  · subst k
    have same : P2L377S1O0.box = b := Option.some.inj (sourceP2L377S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0000.rowP2L377S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0000
