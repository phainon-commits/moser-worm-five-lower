import Cloud.Route.Crop.AppliedLinksPart0848Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,820,3,0),P848L820S3O0.box),((848,832,3,0),P848L832S3O0.box),((848,836,5,0),P848L836S5O0.box),((848,848,3,0),P848L848S3O0.box),((848,848,4,0),P848L848S4O0.box),((848,849,1,0),P848L849S1O0.box),((848,850,12,0),P848L850S12O0.box),((848,860,2,0),P848L860S2O0.box),((848,860,3,0),P848L860S3O0.box),((848,860,6,0),P848L860S6O0.box),((848,983,2,0),P848L983S2O0.box),((848,1001,4,0),P848L1001S4O0.box),((848,1020,1,0),P848L1020S1O0.box),((848,1025,1,0),P848L1025S1O0.box),((848,1076,2,0),P848L1076S2O0.box),((848,1076,3,0),P848L1076S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L820S3O0 : source (848,820,3,0) = some P848L820S3O0.box := by decide +kernel
theorem sourceP848L832S3O0 : source (848,832,3,0) = some P848L832S3O0.box := by decide +kernel
theorem sourceP848L836S5O0 : source (848,836,5,0) = some P848L836S5O0.box := by decide +kernel
theorem sourceP848L848S3O0 : source (848,848,3,0) = some P848L848S3O0.box := by decide +kernel
theorem sourceP848L848S4O0 : source (848,848,4,0) = some P848L848S4O0.box := by decide +kernel
theorem sourceP848L849S1O0 : source (848,849,1,0) = some P848L849S1O0.box := by decide +kernel
theorem sourceP848L850S12O0 : source (848,850,12,0) = some P848L850S12O0.box := by decide +kernel
theorem sourceP848L860S2O0 : source (848,860,2,0) = some P848L860S2O0.box := by decide +kernel
theorem sourceP848L860S3O0 : source (848,860,3,0) = some P848L860S3O0.box := by decide +kernel
theorem sourceP848L860S6O0 : source (848,860,6,0) = some P848L860S6O0.box := by decide +kernel
theorem sourceP848L983S2O0 : source (848,983,2,0) = some P848L983S2O0.box := by decide +kernel
theorem sourceP848L1001S4O0 : source (848,1001,4,0) = some P848L1001S4O0.box := by decide +kernel
theorem sourceP848L1020S1O0 : source (848,1020,1,0) = some P848L1020S1O0.box := by decide +kernel
theorem sourceP848L1025S1O0 : source (848,1025,1,0) = some P848L1025S1O0.box := by decide +kernel
theorem sourceP848L1076S2O0 : source (848,1076,2,0) = some P848L1076S2O0.box := by decide +kernel
theorem sourceP848L1076S3O0 : source (848,1076,3,0) = some P848L1076S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,820,3,0) ∨ k = (848,832,3,0) ∨ k = (848,836,5,0) ∨ k = (848,848,3,0) ∨ k = (848,848,4,0) ∨ k = (848,849,1,0) ∨ k = (848,850,12,0) ∨ k = (848,860,2,0) ∨ k = (848,860,3,0) ∨ k = (848,860,6,0) ∨ k = (848,983,2,0) ∨ k = (848,1001,4,0) ∨ k = (848,1020,1,0) ∨ k = (848,1025,1,0) ∨ k = (848,1076,2,0) ∨ k = (848,1076,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L820S3O0.box = b := Option.some.inj (sourceP848L820S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L820S3O0 p w inside
  · subst k
    have same : P848L832S3O0.box = b := Option.some.inj (sourceP848L832S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L832S3O0 p w inside
  · subst k
    have same : P848L836S5O0.box = b := Option.some.inj (sourceP848L836S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L836S5O0 p w inside
  · subst k
    have same : P848L848S3O0.box = b := Option.some.inj (sourceP848L848S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L848S3O0 p w inside
  · subst k
    have same : P848L848S4O0.box = b := Option.some.inj (sourceP848L848S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L848S4O0 p w inside
  · subst k
    have same : P848L849S1O0.box = b := Option.some.inj (sourceP848L849S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L849S1O0 p w inside
  · subst k
    have same : P848L850S12O0.box = b := Option.some.inj (sourceP848L850S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L850S12O0 p w inside
  · subst k
    have same : P848L860S2O0.box = b := Option.some.inj (sourceP848L860S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L860S2O0 p w inside
  · subst k
    have same : P848L860S3O0.box = b := Option.some.inj (sourceP848L860S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L860S3O0 p w inside
  · subst k
    have same : P848L860S6O0.box = b := Option.some.inj (sourceP848L860S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L860S6O0 p w inside
  · subst k
    have same : P848L983S2O0.box = b := Option.some.inj (sourceP848L983S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L983S2O0 p w inside
  · subst k
    have same : P848L1001S4O0.box = b := Option.some.inj (sourceP848L1001S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L1001S4O0 p w inside
  · subst k
    have same : P848L1020S1O0.box = b := Option.some.inj (sourceP848L1020S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L1020S1O0 p w inside
  · subst k
    have same : P848L1025S1O0.box = b := Option.some.inj (sourceP848L1025S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L1025S1O0 p w inside
  · subst k
    have same : P848L1076S2O0.box = b := Option.some.inj (sourceP848L1076S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L1076S2O0 p w inside
  · subst k
    have same : P848L1076S3O0.box = b := Option.some.inj (sourceP848L1076S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0003.rowP848L1076S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0003
