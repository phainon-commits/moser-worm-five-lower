import Cloud.Route.Crop.AppliedLinksPart0992Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0992Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((992,1944,0,0),P992L1944S0O0.box),((992,1944,1,0),P992L1944S1O0.box),((992,1944,2,0),P992L1944S2O0.box),((992,1944,3,0),P992L1944S3O0.box),((992,1944,4,0),P992L1944S4O0.box),((992,1944,5,0),P992L1944S5O0.box),((992,1944,6,0),P992L1944S6O0.box),((992,1944,8,0),P992L1944S8O0.box),((992,1944,9,0),P992L1944S9O0.box),((992,2086,1,0),P992L2086S1O0.box),((992,2097,0,0),P992L2097S0O0.box),((992,2097,1,0),P992L2097S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP992L1944S0O0 : source (992,1944,0,0) = some P992L1944S0O0.box := by decide +kernel
theorem sourceP992L1944S1O0 : source (992,1944,1,0) = some P992L1944S1O0.box := by decide +kernel
theorem sourceP992L1944S2O0 : source (992,1944,2,0) = some P992L1944S2O0.box := by decide +kernel
theorem sourceP992L1944S3O0 : source (992,1944,3,0) = some P992L1944S3O0.box := by decide +kernel
theorem sourceP992L1944S4O0 : source (992,1944,4,0) = some P992L1944S4O0.box := by decide +kernel
theorem sourceP992L1944S5O0 : source (992,1944,5,0) = some P992L1944S5O0.box := by decide +kernel
theorem sourceP992L1944S6O0 : source (992,1944,6,0) = some P992L1944S6O0.box := by decide +kernel
theorem sourceP992L1944S8O0 : source (992,1944,8,0) = some P992L1944S8O0.box := by decide +kernel
theorem sourceP992L1944S9O0 : source (992,1944,9,0) = some P992L1944S9O0.box := by decide +kernel
theorem sourceP992L2086S1O0 : source (992,2086,1,0) = some P992L2086S1O0.box := by decide +kernel
theorem sourceP992L2097S0O0 : source (992,2097,0,0) = some P992L2097S0O0.box := by decide +kernel
theorem sourceP992L2097S1O0 : source (992,2097,1,0) = some P992L2097S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (992,1944,0,0) ∨ k = (992,1944,1,0) ∨ k = (992,1944,2,0) ∨ k = (992,1944,3,0) ∨ k = (992,1944,4,0) ∨ k = (992,1944,5,0) ∨ k = (992,1944,6,0) ∨ k = (992,1944,8,0) ∨ k = (992,1944,9,0) ∨ k = (992,2086,1,0) ∨ k = (992,2097,0,0) ∨ k = (992,2097,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0992.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · subst k
    have same : P992L1944S0O0.box = b := Option.some.inj (sourceP992L1944S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L1944S0O0 p w inside
  · subst k
    have same : P992L1944S1O0.box = b := Option.some.inj (sourceP992L1944S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L1944S1O0 p w inside
  · subst k
    have same : P992L1944S2O0.box = b := Option.some.inj (sourceP992L1944S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L1944S2O0 p w inside
  · subst k
    have same : P992L1944S3O0.box = b := Option.some.inj (sourceP992L1944S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L1944S3O0 p w inside
  · subst k
    have same : P992L1944S4O0.box = b := Option.some.inj (sourceP992L1944S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L1944S4O0 p w inside
  · subst k
    have same : P992L1944S5O0.box = b := Option.some.inj (sourceP992L1944S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L1944S5O0 p w inside
  · subst k
    have same : P992L1944S6O0.box = b := Option.some.inj (sourceP992L1944S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L1944S6O0 p w inside
  · subst k
    have same : P992L1944S8O0.box = b := Option.some.inj (sourceP992L1944S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L1944S8O0 p w inside
  · subst k
    have same : P992L1944S9O0.box = b := Option.some.inj (sourceP992L1944S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L1944S9O0 p w inside
  · subst k
    have same : P992L2086S1O0.box = b := Option.some.inj (sourceP992L2086S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L2086S1O0 p w inside
  · subst k
    have same : P992L2097S0O0.box = b := Option.some.inj (sourceP992L2097S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L2097S0O0 p w inside
  · subst k
    have same : P992L2097S1O0.box = b := Option.some.inj (sourceP992L2097S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0002.rowP992L2097S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0992Block0002
