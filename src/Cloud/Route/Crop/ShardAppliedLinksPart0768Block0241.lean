import Cloud.Route.Crop.AppliedLinksPart0768Block0241
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0241
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,31062,11,0),P768L31062S11O0.box),((768,31177,6,0),P768L31177S6O0.box),((768,31177,7,0),P768L31177S7O0.box),((768,31609,0,0),P768L31609S0O0.box),((768,32001,6,0),P768L32001S6O0.box),((768,32001,7,0),P768L32001S7O0.box),((768,32002,6,0),P768L32002S6O0.box),((768,32002,7,0),P768L32002S7O0.box),((768,32274,0,0),P768L32274S0O0.box),((768,32345,0,0),P768L32345S0O0.box),((768,32345,1,0),P768L32345S1O0.box),((768,32345,2,0),P768L32345S2O0.box),((768,32345,3,0),P768L32345S3O0.box),((768,32354,3,0),P768L32354S3O0.box),((768,32361,0,0),P768L32361S0O0.box),((768,32361,6,0),P768L32361S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L31062S11O0 : source (768,31062,11,0) = some P768L31062S11O0.box := by decide +kernel
theorem sourceP768L31177S6O0 : source (768,31177,6,0) = some P768L31177S6O0.box := by decide +kernel
theorem sourceP768L31177S7O0 : source (768,31177,7,0) = some P768L31177S7O0.box := by decide +kernel
theorem sourceP768L31609S0O0 : source (768,31609,0,0) = some P768L31609S0O0.box := by decide +kernel
theorem sourceP768L32001S6O0 : source (768,32001,6,0) = some P768L32001S6O0.box := by decide +kernel
theorem sourceP768L32001S7O0 : source (768,32001,7,0) = some P768L32001S7O0.box := by decide +kernel
theorem sourceP768L32002S6O0 : source (768,32002,6,0) = some P768L32002S6O0.box := by decide +kernel
theorem sourceP768L32002S7O0 : source (768,32002,7,0) = some P768L32002S7O0.box := by decide +kernel
theorem sourceP768L32274S0O0 : source (768,32274,0,0) = some P768L32274S0O0.box := by decide +kernel
theorem sourceP768L32345S0O0 : source (768,32345,0,0) = some P768L32345S0O0.box := by decide +kernel
theorem sourceP768L32345S1O0 : source (768,32345,1,0) = some P768L32345S1O0.box := by decide +kernel
theorem sourceP768L32345S2O0 : source (768,32345,2,0) = some P768L32345S2O0.box := by decide +kernel
theorem sourceP768L32345S3O0 : source (768,32345,3,0) = some P768L32345S3O0.box := by decide +kernel
theorem sourceP768L32354S3O0 : source (768,32354,3,0) = some P768L32354S3O0.box := by decide +kernel
theorem sourceP768L32361S0O0 : source (768,32361,0,0) = some P768L32361S0O0.box := by decide +kernel
theorem sourceP768L32361S6O0 : source (768,32361,6,0) = some P768L32361S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,31062,11,0) ∨ k = (768,31177,6,0) ∨ k = (768,31177,7,0) ∨ k = (768,31609,0,0) ∨ k = (768,32001,6,0) ∨ k = (768,32001,7,0) ∨ k = (768,32002,6,0) ∨ k = (768,32002,7,0) ∨ k = (768,32274,0,0) ∨ k = (768,32345,0,0) ∨ k = (768,32345,1,0) ∨ k = (768,32345,2,0) ∨ k = (768,32345,3,0) ∨ k = (768,32354,3,0) ∨ k = (768,32361,0,0) ∨ k = (768,32361,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L31062S11O0.box = b := Option.some.inj (sourceP768L31062S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L31062S11O0 p w inside
  · subst k
    have same : P768L31177S6O0.box = b := Option.some.inj (sourceP768L31177S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L31177S6O0 p w inside
  · subst k
    have same : P768L31177S7O0.box = b := Option.some.inj (sourceP768L31177S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L31177S7O0 p w inside
  · subst k
    have same : P768L31609S0O0.box = b := Option.some.inj (sourceP768L31609S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L31609S0O0 p w inside
  · subst k
    have same : P768L32001S6O0.box = b := Option.some.inj (sourceP768L32001S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32001S6O0 p w inside
  · subst k
    have same : P768L32001S7O0.box = b := Option.some.inj (sourceP768L32001S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32001S7O0 p w inside
  · subst k
    have same : P768L32002S6O0.box = b := Option.some.inj (sourceP768L32002S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32002S6O0 p w inside
  · subst k
    have same : P768L32002S7O0.box = b := Option.some.inj (sourceP768L32002S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32002S7O0 p w inside
  · subst k
    have same : P768L32274S0O0.box = b := Option.some.inj (sourceP768L32274S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32274S0O0 p w inside
  · subst k
    have same : P768L32345S0O0.box = b := Option.some.inj (sourceP768L32345S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32345S0O0 p w inside
  · subst k
    have same : P768L32345S1O0.box = b := Option.some.inj (sourceP768L32345S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32345S1O0 p w inside
  · subst k
    have same : P768L32345S2O0.box = b := Option.some.inj (sourceP768L32345S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32345S2O0 p w inside
  · subst k
    have same : P768L32345S3O0.box = b := Option.some.inj (sourceP768L32345S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32345S3O0 p w inside
  · subst k
    have same : P768L32354S3O0.box = b := Option.some.inj (sourceP768L32354S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32354S3O0 p w inside
  · subst k
    have same : P768L32361S0O0.box = b := Option.some.inj (sourceP768L32361S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32361S0O0 p w inside
  · subst k
    have same : P768L32361S6O0.box = b := Option.some.inj (sourceP768L32361S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0241.rowP768L32361S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0241
