import Cloud.Route.Crop.AppliedLinksPart0129Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0129Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((129,1023,0,0),P129L1023S0O0.box),((129,1026,1,0),P129L1026S1O0.box),((129,1026,3,0),P129L1026S3O0.box),((129,1026,4,0),P129L1026S4O0.box),((129,1026,5,0),P129L1026S5O0.box),((129,1026,6,0),P129L1026S6O0.box),((129,1026,8,0),P129L1026S8O0.box),((129,1026,9,0),P129L1026S9O0.box),((129,1026,10,0),P129L1026S10O0.box),((129,1305,0,0),P129L1305S0O0.box),((129,1305,2,0),P129L1305S2O0.box),((129,1305,3,0),P129L1305S3O0.box),((129,1305,4,0),P129L1305S4O0.box),((129,1305,8,0),P129L1305S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP129L1023S0O0 : source (129,1023,0,0) = some P129L1023S0O0.box := by decide +kernel
theorem sourceP129L1026S1O0 : source (129,1026,1,0) = some P129L1026S1O0.box := by decide +kernel
theorem sourceP129L1026S3O0 : source (129,1026,3,0) = some P129L1026S3O0.box := by decide +kernel
theorem sourceP129L1026S4O0 : source (129,1026,4,0) = some P129L1026S4O0.box := by decide +kernel
theorem sourceP129L1026S5O0 : source (129,1026,5,0) = some P129L1026S5O0.box := by decide +kernel
theorem sourceP129L1026S6O0 : source (129,1026,6,0) = some P129L1026S6O0.box := by decide +kernel
theorem sourceP129L1026S8O0 : source (129,1026,8,0) = some P129L1026S8O0.box := by decide +kernel
theorem sourceP129L1026S9O0 : source (129,1026,9,0) = some P129L1026S9O0.box := by decide +kernel
theorem sourceP129L1026S10O0 : source (129,1026,10,0) = some P129L1026S10O0.box := by decide +kernel
theorem sourceP129L1305S0O0 : source (129,1305,0,0) = some P129L1305S0O0.box := by decide +kernel
theorem sourceP129L1305S2O0 : source (129,1305,2,0) = some P129L1305S2O0.box := by decide +kernel
theorem sourceP129L1305S3O0 : source (129,1305,3,0) = some P129L1305S3O0.box := by decide +kernel
theorem sourceP129L1305S4O0 : source (129,1305,4,0) = some P129L1305S4O0.box := by decide +kernel
theorem sourceP129L1305S8O0 : source (129,1305,8,0) = some P129L1305S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (129,1023,0,0) ∨ k = (129,1026,1,0) ∨ k = (129,1026,3,0) ∨ k = (129,1026,4,0) ∨ k = (129,1026,5,0) ∨ k = (129,1026,6,0) ∨ k = (129,1026,8,0) ∨ k = (129,1026,9,0) ∨ k = (129,1026,10,0) ∨ k = (129,1305,0,0) ∨ k = (129,1305,2,0) ∨ k = (129,1305,3,0) ∨ k = (129,1305,4,0) ∨ k = (129,1305,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0129.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · subst k
    have same : P129L1023S0O0.box = b := Option.some.inj (sourceP129L1023S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1023S0O0 p w inside
  · subst k
    have same : P129L1026S1O0.box = b := Option.some.inj (sourceP129L1026S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1026S1O0 p w inside
  · subst k
    have same : P129L1026S3O0.box = b := Option.some.inj (sourceP129L1026S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1026S3O0 p w inside
  · subst k
    have same : P129L1026S4O0.box = b := Option.some.inj (sourceP129L1026S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1026S4O0 p w inside
  · subst k
    have same : P129L1026S5O0.box = b := Option.some.inj (sourceP129L1026S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1026S5O0 p w inside
  · subst k
    have same : P129L1026S6O0.box = b := Option.some.inj (sourceP129L1026S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1026S6O0 p w inside
  · subst k
    have same : P129L1026S8O0.box = b := Option.some.inj (sourceP129L1026S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1026S8O0 p w inside
  · subst k
    have same : P129L1026S9O0.box = b := Option.some.inj (sourceP129L1026S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1026S9O0 p w inside
  · subst k
    have same : P129L1026S10O0.box = b := Option.some.inj (sourceP129L1026S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1026S10O0 p w inside
  · subst k
    have same : P129L1305S0O0.box = b := Option.some.inj (sourceP129L1305S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1305S0O0 p w inside
  · subst k
    have same : P129L1305S2O0.box = b := Option.some.inj (sourceP129L1305S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1305S2O0 p w inside
  · subst k
    have same : P129L1305S3O0.box = b := Option.some.inj (sourceP129L1305S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1305S3O0 p w inside
  · subst k
    have same : P129L1305S4O0.box = b := Option.some.inj (sourceP129L1305S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1305S4O0 p w inside
  · subst k
    have same : P129L1305S8O0.box = b := Option.some.inj (sourceP129L1305S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0129Block0000.rowP129L1305S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0129Block0000
