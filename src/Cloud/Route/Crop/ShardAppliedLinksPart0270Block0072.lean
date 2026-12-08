import Cloud.Route.Crop.AppliedLinksPart0270Block0072
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0072
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,25474,0,0),P270L25474S0O0.box),((270,25488,0,0),P270L25488S0O0.box),((270,26102,0,0),P270L26102S0O0.box),((270,26134,1,0),P270L26134S1O0.box),((270,26134,2,0),P270L26134S2O0.box),((270,26257,3,0),P270L26257S3O0.box),((270,26486,3,0),P270L26486S3O0.box),((270,26907,2,0),P270L26907S2O0.box),((270,26907,3,0),P270L26907S3O0.box),((270,26936,3,0),P270L26936S3O0.box),((270,26949,0,0),P270L26949S0O0.box),((270,26949,1,0),P270L26949S1O0.box),((270,27088,1,0),P270L27088S1O0.box),((270,27088,2,0),P270L27088S2O0.box),((270,27113,0,0),P270L27113S0O0.box),((270,27113,1,0),P270L27113S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L25474S0O0 : source (270,25474,0,0) = some P270L25474S0O0.box := by decide +kernel
theorem sourceP270L25488S0O0 : source (270,25488,0,0) = some P270L25488S0O0.box := by decide +kernel
theorem sourceP270L26102S0O0 : source (270,26102,0,0) = some P270L26102S0O0.box := by decide +kernel
theorem sourceP270L26134S1O0 : source (270,26134,1,0) = some P270L26134S1O0.box := by decide +kernel
theorem sourceP270L26134S2O0 : source (270,26134,2,0) = some P270L26134S2O0.box := by decide +kernel
theorem sourceP270L26257S3O0 : source (270,26257,3,0) = some P270L26257S3O0.box := by decide +kernel
theorem sourceP270L26486S3O0 : source (270,26486,3,0) = some P270L26486S3O0.box := by decide +kernel
theorem sourceP270L26907S2O0 : source (270,26907,2,0) = some P270L26907S2O0.box := by decide +kernel
theorem sourceP270L26907S3O0 : source (270,26907,3,0) = some P270L26907S3O0.box := by decide +kernel
theorem sourceP270L26936S3O0 : source (270,26936,3,0) = some P270L26936S3O0.box := by decide +kernel
theorem sourceP270L26949S0O0 : source (270,26949,0,0) = some P270L26949S0O0.box := by decide +kernel
theorem sourceP270L26949S1O0 : source (270,26949,1,0) = some P270L26949S1O0.box := by decide +kernel
theorem sourceP270L27088S1O0 : source (270,27088,1,0) = some P270L27088S1O0.box := by decide +kernel
theorem sourceP270L27088S2O0 : source (270,27088,2,0) = some P270L27088S2O0.box := by decide +kernel
theorem sourceP270L27113S0O0 : source (270,27113,0,0) = some P270L27113S0O0.box := by decide +kernel
theorem sourceP270L27113S1O0 : source (270,27113,1,0) = some P270L27113S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,25474,0,0) ∨ k = (270,25488,0,0) ∨ k = (270,26102,0,0) ∨ k = (270,26134,1,0) ∨ k = (270,26134,2,0) ∨ k = (270,26257,3,0) ∨ k = (270,26486,3,0) ∨ k = (270,26907,2,0) ∨ k = (270,26907,3,0) ∨ k = (270,26936,3,0) ∨ k = (270,26949,0,0) ∨ k = (270,26949,1,0) ∨ k = (270,27088,1,0) ∨ k = (270,27088,2,0) ∨ k = (270,27113,0,0) ∨ k = (270,27113,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L25474S0O0.box = b := Option.some.inj (sourceP270L25474S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L25474S0O0 p w inside
  · subst k
    have same : P270L25488S0O0.box = b := Option.some.inj (sourceP270L25488S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L25488S0O0 p w inside
  · subst k
    have same : P270L26102S0O0.box = b := Option.some.inj (sourceP270L26102S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L26102S0O0 p w inside
  · subst k
    have same : P270L26134S1O0.box = b := Option.some.inj (sourceP270L26134S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L26134S1O0 p w inside
  · subst k
    have same : P270L26134S2O0.box = b := Option.some.inj (sourceP270L26134S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L26134S2O0 p w inside
  · subst k
    have same : P270L26257S3O0.box = b := Option.some.inj (sourceP270L26257S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L26257S3O0 p w inside
  · subst k
    have same : P270L26486S3O0.box = b := Option.some.inj (sourceP270L26486S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L26486S3O0 p w inside
  · subst k
    have same : P270L26907S2O0.box = b := Option.some.inj (sourceP270L26907S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L26907S2O0 p w inside
  · subst k
    have same : P270L26907S3O0.box = b := Option.some.inj (sourceP270L26907S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L26907S3O0 p w inside
  · subst k
    have same : P270L26936S3O0.box = b := Option.some.inj (sourceP270L26936S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L26936S3O0 p w inside
  · subst k
    have same : P270L26949S0O0.box = b := Option.some.inj (sourceP270L26949S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L26949S0O0 p w inside
  · subst k
    have same : P270L26949S1O0.box = b := Option.some.inj (sourceP270L26949S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L26949S1O0 p w inside
  · subst k
    have same : P270L27088S1O0.box = b := Option.some.inj (sourceP270L27088S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L27088S1O0 p w inside
  · subst k
    have same : P270L27088S2O0.box = b := Option.some.inj (sourceP270L27088S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L27088S2O0 p w inside
  · subst k
    have same : P270L27113S0O0.box = b := Option.some.inj (sourceP270L27113S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L27113S0O0 p w inside
  · subst k
    have same : P270L27113S1O0.box = b := Option.some.inj (sourceP270L27113S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0072.rowP270L27113S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0072
