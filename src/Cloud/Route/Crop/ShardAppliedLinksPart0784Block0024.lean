import Cloud.Route.Crop.AppliedLinksPart0784Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,14025,0,0),P784L14025S0O0.box),((784,14025,1,0),P784L14025S1O0.box),((784,14025,2,0),P784L14025S2O0.box),((784,14025,3,0),P784L14025S3O0.box),((784,14233,0,0),P784L14233S0O0.box),((784,14233,1,0),P784L14233S1O0.box),((784,14234,0,0),P784L14234S0O0.box),((784,14234,1,0),P784L14234S1O0.box),((784,14234,2,0),P784L14234S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L14025S0O0 : source (784,14025,0,0) = some P784L14025S0O0.box := by decide +kernel
theorem sourceP784L14025S1O0 : source (784,14025,1,0) = some P784L14025S1O0.box := by decide +kernel
theorem sourceP784L14025S2O0 : source (784,14025,2,0) = some P784L14025S2O0.box := by decide +kernel
theorem sourceP784L14025S3O0 : source (784,14025,3,0) = some P784L14025S3O0.box := by decide +kernel
theorem sourceP784L14233S0O0 : source (784,14233,0,0) = some P784L14233S0O0.box := by decide +kernel
theorem sourceP784L14233S1O0 : source (784,14233,1,0) = some P784L14233S1O0.box := by decide +kernel
theorem sourceP784L14234S0O0 : source (784,14234,0,0) = some P784L14234S0O0.box := by decide +kernel
theorem sourceP784L14234S1O0 : source (784,14234,1,0) = some P784L14234S1O0.box := by decide +kernel
theorem sourceP784L14234S2O0 : source (784,14234,2,0) = some P784L14234S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,14025,0,0) ∨ k = (784,14025,1,0) ∨ k = (784,14025,2,0) ∨ k = (784,14025,3,0) ∨ k = (784,14233,0,0) ∨ k = (784,14233,1,0) ∨ k = (784,14234,0,0) ∨ k = (784,14234,1,0) ∨ k = (784,14234,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P784L14025S0O0.box = b := Option.some.inj (sourceP784L14025S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0024.rowP784L14025S0O0 p w inside
  · subst k
    have same : P784L14025S1O0.box = b := Option.some.inj (sourceP784L14025S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0024.rowP784L14025S1O0 p w inside
  · subst k
    have same : P784L14025S2O0.box = b := Option.some.inj (sourceP784L14025S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0024.rowP784L14025S2O0 p w inside
  · subst k
    have same : P784L14025S3O0.box = b := Option.some.inj (sourceP784L14025S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0024.rowP784L14025S3O0 p w inside
  · subst k
    have same : P784L14233S0O0.box = b := Option.some.inj (sourceP784L14233S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0024.rowP784L14233S0O0 p w inside
  · subst k
    have same : P784L14233S1O0.box = b := Option.some.inj (sourceP784L14233S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0024.rowP784L14233S1O0 p w inside
  · subst k
    have same : P784L14234S0O0.box = b := Option.some.inj (sourceP784L14234S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0024.rowP784L14234S0O0 p w inside
  · subst k
    have same : P784L14234S1O0.box = b := Option.some.inj (sourceP784L14234S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0024.rowP784L14234S1O0 p w inside
  · subst k
    have same : P784L14234S2O0.box = b := Option.some.inj (sourceP784L14234S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0024.rowP784L14234S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0024
