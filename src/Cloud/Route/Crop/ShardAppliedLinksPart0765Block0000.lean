import Cloud.Route.Crop.AppliedLinksPart0765Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0765Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((765,35,1,0),P765L35S1O0.box),((765,35,3,0),P765L35S3O0.box),((765,35,6,0),P765L35S6O0.box),((765,35,8,0),P765L35S8O0.box),((765,35,9,0),P765L35S9O0.box),((765,35,10,0),P765L35S10O0.box),((765,35,12,0),P765L35S12O0.box),((765,35,14,0),P765L35S14O0.box),((765,35,16,0),P765L35S16O0.box),((765,35,17,0),P765L35S17O0.box),((765,35,19,0),P765L35S19O0.box),((765,35,21,0),P765L35S21O0.box),((765,35,22,0),P765L35S22O0.box),((765,35,23,0),P765L35S23O0.box),((765,35,24,0),P765L35S24O0.box),((765,51,0,0),P765L51S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP765L35S1O0 : source (765,35,1,0) = some P765L35S1O0.box := by decide +kernel
theorem sourceP765L35S3O0 : source (765,35,3,0) = some P765L35S3O0.box := by decide +kernel
theorem sourceP765L35S6O0 : source (765,35,6,0) = some P765L35S6O0.box := by decide +kernel
theorem sourceP765L35S8O0 : source (765,35,8,0) = some P765L35S8O0.box := by decide +kernel
theorem sourceP765L35S9O0 : source (765,35,9,0) = some P765L35S9O0.box := by decide +kernel
theorem sourceP765L35S10O0 : source (765,35,10,0) = some P765L35S10O0.box := by decide +kernel
theorem sourceP765L35S12O0 : source (765,35,12,0) = some P765L35S12O0.box := by decide +kernel
theorem sourceP765L35S14O0 : source (765,35,14,0) = some P765L35S14O0.box := by decide +kernel
theorem sourceP765L35S16O0 : source (765,35,16,0) = some P765L35S16O0.box := by decide +kernel
theorem sourceP765L35S17O0 : source (765,35,17,0) = some P765L35S17O0.box := by decide +kernel
theorem sourceP765L35S19O0 : source (765,35,19,0) = some P765L35S19O0.box := by decide +kernel
theorem sourceP765L35S21O0 : source (765,35,21,0) = some P765L35S21O0.box := by decide +kernel
theorem sourceP765L35S22O0 : source (765,35,22,0) = some P765L35S22O0.box := by decide +kernel
theorem sourceP765L35S23O0 : source (765,35,23,0) = some P765L35S23O0.box := by decide +kernel
theorem sourceP765L35S24O0 : source (765,35,24,0) = some P765L35S24O0.box := by decide +kernel
theorem sourceP765L51S0O0 : source (765,51,0,0) = some P765L51S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (765,35,1,0) ∨ k = (765,35,3,0) ∨ k = (765,35,6,0) ∨ k = (765,35,8,0) ∨ k = (765,35,9,0) ∨ k = (765,35,10,0) ∨ k = (765,35,12,0) ∨ k = (765,35,14,0) ∨ k = (765,35,16,0) ∨ k = (765,35,17,0) ∨ k = (765,35,19,0) ∨ k = (765,35,21,0) ∨ k = (765,35,22,0) ∨ k = (765,35,23,0) ∨ k = (765,35,24,0) ∨ k = (765,51,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0765.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P765L35S1O0.box = b := Option.some.inj (sourceP765L35S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S1O0 p w inside
  · subst k
    have same : P765L35S3O0.box = b := Option.some.inj (sourceP765L35S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S3O0 p w inside
  · subst k
    have same : P765L35S6O0.box = b := Option.some.inj (sourceP765L35S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S6O0 p w inside
  · subst k
    have same : P765L35S8O0.box = b := Option.some.inj (sourceP765L35S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S8O0 p w inside
  · subst k
    have same : P765L35S9O0.box = b := Option.some.inj (sourceP765L35S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S9O0 p w inside
  · subst k
    have same : P765L35S10O0.box = b := Option.some.inj (sourceP765L35S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S10O0 p w inside
  · subst k
    have same : P765L35S12O0.box = b := Option.some.inj (sourceP765L35S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S12O0 p w inside
  · subst k
    have same : P765L35S14O0.box = b := Option.some.inj (sourceP765L35S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S14O0 p w inside
  · subst k
    have same : P765L35S16O0.box = b := Option.some.inj (sourceP765L35S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S16O0 p w inside
  · subst k
    have same : P765L35S17O0.box = b := Option.some.inj (sourceP765L35S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S17O0 p w inside
  · subst k
    have same : P765L35S19O0.box = b := Option.some.inj (sourceP765L35S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S19O0 p w inside
  · subst k
    have same : P765L35S21O0.box = b := Option.some.inj (sourceP765L35S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S21O0 p w inside
  · subst k
    have same : P765L35S22O0.box = b := Option.some.inj (sourceP765L35S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S22O0 p w inside
  · subst k
    have same : P765L35S23O0.box = b := Option.some.inj (sourceP765L35S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S23O0 p w inside
  · subst k
    have same : P765L35S24O0.box = b := Option.some.inj (sourceP765L35S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L35S24O0 p w inside
  · subst k
    have same : P765L51S0O0.box = b := Option.some.inj (sourceP765L51S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0000.rowP765L51S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0765Block0000
