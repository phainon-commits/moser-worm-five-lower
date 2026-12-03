import Cloud.Route.Crop.AppliedLinksPart0864Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0864Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((864,231,0,0),P864L231S0O0.box),((864,231,1,0),P864L231S1O0.box),((864,231,8,0),P864L231S8O0.box),((864,231,9,0),P864L231S9O0.box),((864,310,0,0),P864L310S0O0.box),((864,310,1,0),P864L310S1O0.box),((864,317,0,0),P864L317S0O0.box),((864,627,0,0),P864L627S0O0.box),((864,700,0,0),P864L700S0O0.box),((864,710,2,0),P864L710S2O0.box),((864,710,3,0),P864L710S3O0.box),((864,813,0,0),P864L813S0O0.box),((864,873,0,0),P864L873S0O0.box),((864,873,1,0),P864L873S1O0.box),((864,873,2,0),P864L873S2O0.box),((864,873,3,0),P864L873S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP864L231S0O0 : source (864,231,0,0) = some P864L231S0O0.box := by decide +kernel
theorem sourceP864L231S1O0 : source (864,231,1,0) = some P864L231S1O0.box := by decide +kernel
theorem sourceP864L231S8O0 : source (864,231,8,0) = some P864L231S8O0.box := by decide +kernel
theorem sourceP864L231S9O0 : source (864,231,9,0) = some P864L231S9O0.box := by decide +kernel
theorem sourceP864L310S0O0 : source (864,310,0,0) = some P864L310S0O0.box := by decide +kernel
theorem sourceP864L310S1O0 : source (864,310,1,0) = some P864L310S1O0.box := by decide +kernel
theorem sourceP864L317S0O0 : source (864,317,0,0) = some P864L317S0O0.box := by decide +kernel
theorem sourceP864L627S0O0 : source (864,627,0,0) = some P864L627S0O0.box := by decide +kernel
theorem sourceP864L700S0O0 : source (864,700,0,0) = some P864L700S0O0.box := by decide +kernel
theorem sourceP864L710S2O0 : source (864,710,2,0) = some P864L710S2O0.box := by decide +kernel
theorem sourceP864L710S3O0 : source (864,710,3,0) = some P864L710S3O0.box := by decide +kernel
theorem sourceP864L813S0O0 : source (864,813,0,0) = some P864L813S0O0.box := by decide +kernel
theorem sourceP864L873S0O0 : source (864,873,0,0) = some P864L873S0O0.box := by decide +kernel
theorem sourceP864L873S1O0 : source (864,873,1,0) = some P864L873S1O0.box := by decide +kernel
theorem sourceP864L873S2O0 : source (864,873,2,0) = some P864L873S2O0.box := by decide +kernel
theorem sourceP864L873S3O0 : source (864,873,3,0) = some P864L873S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (864,231,0,0) ∨ k = (864,231,1,0) ∨ k = (864,231,8,0) ∨ k = (864,231,9,0) ∨ k = (864,310,0,0) ∨ k = (864,310,1,0) ∨ k = (864,317,0,0) ∨ k = (864,627,0,0) ∨ k = (864,700,0,0) ∨ k = (864,710,2,0) ∨ k = (864,710,3,0) ∨ k = (864,813,0,0) ∨ k = (864,873,0,0) ∨ k = (864,873,1,0) ∨ k = (864,873,2,0) ∨ k = (864,873,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0864.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P864L231S0O0.box = b := Option.some.inj (sourceP864L231S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L231S0O0 p w inside
  · subst k
    have same : P864L231S1O0.box = b := Option.some.inj (sourceP864L231S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L231S1O0 p w inside
  · subst k
    have same : P864L231S8O0.box = b := Option.some.inj (sourceP864L231S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L231S8O0 p w inside
  · subst k
    have same : P864L231S9O0.box = b := Option.some.inj (sourceP864L231S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L231S9O0 p w inside
  · subst k
    have same : P864L310S0O0.box = b := Option.some.inj (sourceP864L310S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L310S0O0 p w inside
  · subst k
    have same : P864L310S1O0.box = b := Option.some.inj (sourceP864L310S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L310S1O0 p w inside
  · subst k
    have same : P864L317S0O0.box = b := Option.some.inj (sourceP864L317S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L317S0O0 p w inside
  · subst k
    have same : P864L627S0O0.box = b := Option.some.inj (sourceP864L627S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L627S0O0 p w inside
  · subst k
    have same : P864L700S0O0.box = b := Option.some.inj (sourceP864L700S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L700S0O0 p w inside
  · subst k
    have same : P864L710S2O0.box = b := Option.some.inj (sourceP864L710S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L710S2O0 p w inside
  · subst k
    have same : P864L710S3O0.box = b := Option.some.inj (sourceP864L710S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L710S3O0 p w inside
  · subst k
    have same : P864L813S0O0.box = b := Option.some.inj (sourceP864L813S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L813S0O0 p w inside
  · subst k
    have same : P864L873S0O0.box = b := Option.some.inj (sourceP864L873S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L873S0O0 p w inside
  · subst k
    have same : P864L873S1O0.box = b := Option.some.inj (sourceP864L873S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L873S1O0 p w inside
  · subst k
    have same : P864L873S2O0.box = b := Option.some.inj (sourceP864L873S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L873S2O0 p w inside
  · subst k
    have same : P864L873S3O0.box = b := Option.some.inj (sourceP864L873S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0000.rowP864L873S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0864Block0000
