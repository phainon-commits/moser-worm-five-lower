import Cloud.Route.Crop.AppliedLinksPart0768Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,6941,1,0),P768L6941S1O0.box),((768,6941,2,0),P768L6941S2O0.box),((768,6941,3,0),P768L6941S3O0.box),((768,6941,4,0),P768L6941S4O0.box),((768,6941,5,0),P768L6941S5O0.box),((768,7883,2,0),P768L7883S2O0.box),((768,8068,0,0),P768L8068S0O0.box),((768,8174,0,0),P768L8174S0O0.box),((768,8174,1,0),P768L8174S1O0.box),((768,8672,1,0),P768L8672S1O0.box),((768,8967,0,0),P768L8967S0O0.box),((768,8967,1,0),P768L8967S1O0.box),((768,9481,2,0),P768L9481S2O0.box),((768,9481,3,0),P768L9481S3O0.box),((768,9523,1,0),P768L9523S1O0.box),((768,9649,0,0),P768L9649S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L6941S1O0 : source (768,6941,1,0) = some P768L6941S1O0.box := by decide +kernel
theorem sourceP768L6941S2O0 : source (768,6941,2,0) = some P768L6941S2O0.box := by decide +kernel
theorem sourceP768L6941S3O0 : source (768,6941,3,0) = some P768L6941S3O0.box := by decide +kernel
theorem sourceP768L6941S4O0 : source (768,6941,4,0) = some P768L6941S4O0.box := by decide +kernel
theorem sourceP768L6941S5O0 : source (768,6941,5,0) = some P768L6941S5O0.box := by decide +kernel
theorem sourceP768L7883S2O0 : source (768,7883,2,0) = some P768L7883S2O0.box := by decide +kernel
theorem sourceP768L8068S0O0 : source (768,8068,0,0) = some P768L8068S0O0.box := by decide +kernel
theorem sourceP768L8174S0O0 : source (768,8174,0,0) = some P768L8174S0O0.box := by decide +kernel
theorem sourceP768L8174S1O0 : source (768,8174,1,0) = some P768L8174S1O0.box := by decide +kernel
theorem sourceP768L8672S1O0 : source (768,8672,1,0) = some P768L8672S1O0.box := by decide +kernel
theorem sourceP768L8967S0O0 : source (768,8967,0,0) = some P768L8967S0O0.box := by decide +kernel
theorem sourceP768L8967S1O0 : source (768,8967,1,0) = some P768L8967S1O0.box := by decide +kernel
theorem sourceP768L9481S2O0 : source (768,9481,2,0) = some P768L9481S2O0.box := by decide +kernel
theorem sourceP768L9481S3O0 : source (768,9481,3,0) = some P768L9481S3O0.box := by decide +kernel
theorem sourceP768L9523S1O0 : source (768,9523,1,0) = some P768L9523S1O0.box := by decide +kernel
theorem sourceP768L9649S0O0 : source (768,9649,0,0) = some P768L9649S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,6941,1,0) ∨ k = (768,6941,2,0) ∨ k = (768,6941,3,0) ∨ k = (768,6941,4,0) ∨ k = (768,6941,5,0) ∨ k = (768,7883,2,0) ∨ k = (768,8068,0,0) ∨ k = (768,8174,0,0) ∨ k = (768,8174,1,0) ∨ k = (768,8672,1,0) ∨ k = (768,8967,0,0) ∨ k = (768,8967,1,0) ∨ k = (768,9481,2,0) ∨ k = (768,9481,3,0) ∨ k = (768,9523,1,0) ∨ k = (768,9649,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L6941S1O0.box = b := Option.some.inj (sourceP768L6941S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L6941S1O0 p w inside
  · subst k
    have same : P768L6941S2O0.box = b := Option.some.inj (sourceP768L6941S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L6941S2O0 p w inside
  · subst k
    have same : P768L6941S3O0.box = b := Option.some.inj (sourceP768L6941S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L6941S3O0 p w inside
  · subst k
    have same : P768L6941S4O0.box = b := Option.some.inj (sourceP768L6941S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L6941S4O0 p w inside
  · subst k
    have same : P768L6941S5O0.box = b := Option.some.inj (sourceP768L6941S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L6941S5O0 p w inside
  · subst k
    have same : P768L7883S2O0.box = b := Option.some.inj (sourceP768L7883S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L7883S2O0 p w inside
  · subst k
    have same : P768L8068S0O0.box = b := Option.some.inj (sourceP768L8068S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L8068S0O0 p w inside
  · subst k
    have same : P768L8174S0O0.box = b := Option.some.inj (sourceP768L8174S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L8174S0O0 p w inside
  · subst k
    have same : P768L8174S1O0.box = b := Option.some.inj (sourceP768L8174S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L8174S1O0 p w inside
  · subst k
    have same : P768L8672S1O0.box = b := Option.some.inj (sourceP768L8672S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L8672S1O0 p w inside
  · subst k
    have same : P768L8967S0O0.box = b := Option.some.inj (sourceP768L8967S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L8967S0O0 p w inside
  · subst k
    have same : P768L8967S1O0.box = b := Option.some.inj (sourceP768L8967S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L8967S1O0 p w inside
  · subst k
    have same : P768L9481S2O0.box = b := Option.some.inj (sourceP768L9481S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L9481S2O0 p w inside
  · subst k
    have same : P768L9481S3O0.box = b := Option.some.inj (sourceP768L9481S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L9481S3O0 p w inside
  · subst k
    have same : P768L9523S1O0.box = b := Option.some.inj (sourceP768L9523S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L9523S1O0 p w inside
  · subst k
    have same : P768L9649S0O0.box = b := Option.some.inj (sourceP768L9649S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0010.rowP768L9649S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0010
