import Cloud.Route.Crop.AppliedLinksPart0898Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,654,23,0),P898L654S23O0.box),((898,708,0,0),P898L708S0O0.box),((898,725,0,0),P898L725S0O0.box),((898,725,1,0),P898L725S1O0.box),((898,725,2,0),P898L725S2O0.box),((898,725,3,0),P898L725S3O0.box),((898,760,0,0),P898L760S0O0.box),((898,760,6,0),P898L760S6O0.box),((898,760,7,0),P898L760S7O0.box),((898,773,2,0),P898L773S2O0.box),((898,773,3,0),P898L773S3O0.box),((898,773,5,0),P898L773S5O0.box),((898,773,8,0),P898L773S8O0.box),((898,836,0,0),P898L836S0O0.box),((898,1103,3,0),P898L1103S3O0.box),((898,1117,2,0),P898L1117S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L654S23O0 : source (898,654,23,0) = some P898L654S23O0.box := by decide +kernel
theorem sourceP898L708S0O0 : source (898,708,0,0) = some P898L708S0O0.box := by decide +kernel
theorem sourceP898L725S0O0 : source (898,725,0,0) = some P898L725S0O0.box := by decide +kernel
theorem sourceP898L725S1O0 : source (898,725,1,0) = some P898L725S1O0.box := by decide +kernel
theorem sourceP898L725S2O0 : source (898,725,2,0) = some P898L725S2O0.box := by decide +kernel
theorem sourceP898L725S3O0 : source (898,725,3,0) = some P898L725S3O0.box := by decide +kernel
theorem sourceP898L760S0O0 : source (898,760,0,0) = some P898L760S0O0.box := by decide +kernel
theorem sourceP898L760S6O0 : source (898,760,6,0) = some P898L760S6O0.box := by decide +kernel
theorem sourceP898L760S7O0 : source (898,760,7,0) = some P898L760S7O0.box := by decide +kernel
theorem sourceP898L773S2O0 : source (898,773,2,0) = some P898L773S2O0.box := by decide +kernel
theorem sourceP898L773S3O0 : source (898,773,3,0) = some P898L773S3O0.box := by decide +kernel
theorem sourceP898L773S5O0 : source (898,773,5,0) = some P898L773S5O0.box := by decide +kernel
theorem sourceP898L773S8O0 : source (898,773,8,0) = some P898L773S8O0.box := by decide +kernel
theorem sourceP898L836S0O0 : source (898,836,0,0) = some P898L836S0O0.box := by decide +kernel
theorem sourceP898L1103S3O0 : source (898,1103,3,0) = some P898L1103S3O0.box := by decide +kernel
theorem sourceP898L1117S2O0 : source (898,1117,2,0) = some P898L1117S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,654,23,0) ∨ k = (898,708,0,0) ∨ k = (898,725,0,0) ∨ k = (898,725,1,0) ∨ k = (898,725,2,0) ∨ k = (898,725,3,0) ∨ k = (898,760,0,0) ∨ k = (898,760,6,0) ∨ k = (898,760,7,0) ∨ k = (898,773,2,0) ∨ k = (898,773,3,0) ∨ k = (898,773,5,0) ∨ k = (898,773,8,0) ∨ k = (898,836,0,0) ∨ k = (898,1103,3,0) ∨ k = (898,1117,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L654S23O0.box = b := Option.some.inj (sourceP898L654S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L654S23O0 p w inside
  · subst k
    have same : P898L708S0O0.box = b := Option.some.inj (sourceP898L708S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L708S0O0 p w inside
  · subst k
    have same : P898L725S0O0.box = b := Option.some.inj (sourceP898L725S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L725S0O0 p w inside
  · subst k
    have same : P898L725S1O0.box = b := Option.some.inj (sourceP898L725S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L725S1O0 p w inside
  · subst k
    have same : P898L725S2O0.box = b := Option.some.inj (sourceP898L725S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L725S2O0 p w inside
  · subst k
    have same : P898L725S3O0.box = b := Option.some.inj (sourceP898L725S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L725S3O0 p w inside
  · subst k
    have same : P898L760S0O0.box = b := Option.some.inj (sourceP898L760S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L760S0O0 p w inside
  · subst k
    have same : P898L760S6O0.box = b := Option.some.inj (sourceP898L760S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L760S6O0 p w inside
  · subst k
    have same : P898L760S7O0.box = b := Option.some.inj (sourceP898L760S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L760S7O0 p w inside
  · subst k
    have same : P898L773S2O0.box = b := Option.some.inj (sourceP898L773S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L773S2O0 p w inside
  · subst k
    have same : P898L773S3O0.box = b := Option.some.inj (sourceP898L773S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L773S3O0 p w inside
  · subst k
    have same : P898L773S5O0.box = b := Option.some.inj (sourceP898L773S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L773S5O0 p w inside
  · subst k
    have same : P898L773S8O0.box = b := Option.some.inj (sourceP898L773S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L773S8O0 p w inside
  · subst k
    have same : P898L836S0O0.box = b := Option.some.inj (sourceP898L836S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L836S0O0 p w inside
  · subst k
    have same : P898L1103S3O0.box = b := Option.some.inj (sourceP898L1103S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L1103S3O0 p w inside
  · subst k
    have same : P898L1117S2O0.box = b := Option.some.inj (sourceP898L1117S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0002.rowP898L1117S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0002
