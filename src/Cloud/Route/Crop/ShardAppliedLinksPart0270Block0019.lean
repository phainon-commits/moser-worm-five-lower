import Cloud.Route.Crop.AppliedLinksPart0270Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,7943,3,0),P270L7943S3O0.box),((270,7943,4,0),P270L7943S4O0.box),((270,7943,5,0),P270L7943S5O0.box),((270,7943,7,0),P270L7943S7O0.box),((270,7943,8,0),P270L7943S8O0.box),((270,7944,1,0),P270L7944S1O0.box),((270,7944,3,0),P270L7944S3O0.box),((270,7946,2,0),P270L7946S2O0.box),((270,7946,3,0),P270L7946S3O0.box),((270,7946,6,0),P270L7946S6O0.box),((270,7961,0,0),P270L7961S0O0.box),((270,7971,4,0),P270L7971S4O0.box),((270,7981,0,0),P270L7981S0O0.box),((270,7981,1,0),P270L7981S1O0.box),((270,7983,0,0),P270L7983S0O0.box),((270,7983,1,0),P270L7983S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L7943S3O0 : source (270,7943,3,0) = some P270L7943S3O0.box := by decide +kernel
theorem sourceP270L7943S4O0 : source (270,7943,4,0) = some P270L7943S4O0.box := by decide +kernel
theorem sourceP270L7943S5O0 : source (270,7943,5,0) = some P270L7943S5O0.box := by decide +kernel
theorem sourceP270L7943S7O0 : source (270,7943,7,0) = some P270L7943S7O0.box := by decide +kernel
theorem sourceP270L7943S8O0 : source (270,7943,8,0) = some P270L7943S8O0.box := by decide +kernel
theorem sourceP270L7944S1O0 : source (270,7944,1,0) = some P270L7944S1O0.box := by decide +kernel
theorem sourceP270L7944S3O0 : source (270,7944,3,0) = some P270L7944S3O0.box := by decide +kernel
theorem sourceP270L7946S2O0 : source (270,7946,2,0) = some P270L7946S2O0.box := by decide +kernel
theorem sourceP270L7946S3O0 : source (270,7946,3,0) = some P270L7946S3O0.box := by decide +kernel
theorem sourceP270L7946S6O0 : source (270,7946,6,0) = some P270L7946S6O0.box := by decide +kernel
theorem sourceP270L7961S0O0 : source (270,7961,0,0) = some P270L7961S0O0.box := by decide +kernel
theorem sourceP270L7971S4O0 : source (270,7971,4,0) = some P270L7971S4O0.box := by decide +kernel
theorem sourceP270L7981S0O0 : source (270,7981,0,0) = some P270L7981S0O0.box := by decide +kernel
theorem sourceP270L7981S1O0 : source (270,7981,1,0) = some P270L7981S1O0.box := by decide +kernel
theorem sourceP270L7983S0O0 : source (270,7983,0,0) = some P270L7983S0O0.box := by decide +kernel
theorem sourceP270L7983S1O0 : source (270,7983,1,0) = some P270L7983S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,7943,3,0) ∨ k = (270,7943,4,0) ∨ k = (270,7943,5,0) ∨ k = (270,7943,7,0) ∨ k = (270,7943,8,0) ∨ k = (270,7944,1,0) ∨ k = (270,7944,3,0) ∨ k = (270,7946,2,0) ∨ k = (270,7946,3,0) ∨ k = (270,7946,6,0) ∨ k = (270,7961,0,0) ∨ k = (270,7971,4,0) ∨ k = (270,7981,0,0) ∨ k = (270,7981,1,0) ∨ k = (270,7983,0,0) ∨ k = (270,7983,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L7943S3O0.box = b := Option.some.inj (sourceP270L7943S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7943S3O0 p w inside
  · subst k
    have same : P270L7943S4O0.box = b := Option.some.inj (sourceP270L7943S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7943S4O0 p w inside
  · subst k
    have same : P270L7943S5O0.box = b := Option.some.inj (sourceP270L7943S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7943S5O0 p w inside
  · subst k
    have same : P270L7943S7O0.box = b := Option.some.inj (sourceP270L7943S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7943S7O0 p w inside
  · subst k
    have same : P270L7943S8O0.box = b := Option.some.inj (sourceP270L7943S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7943S8O0 p w inside
  · subst k
    have same : P270L7944S1O0.box = b := Option.some.inj (sourceP270L7944S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7944S1O0 p w inside
  · subst k
    have same : P270L7944S3O0.box = b := Option.some.inj (sourceP270L7944S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7944S3O0 p w inside
  · subst k
    have same : P270L7946S2O0.box = b := Option.some.inj (sourceP270L7946S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7946S2O0 p w inside
  · subst k
    have same : P270L7946S3O0.box = b := Option.some.inj (sourceP270L7946S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7946S3O0 p w inside
  · subst k
    have same : P270L7946S6O0.box = b := Option.some.inj (sourceP270L7946S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7946S6O0 p w inside
  · subst k
    have same : P270L7961S0O0.box = b := Option.some.inj (sourceP270L7961S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7961S0O0 p w inside
  · subst k
    have same : P270L7971S4O0.box = b := Option.some.inj (sourceP270L7971S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7971S4O0 p w inside
  · subst k
    have same : P270L7981S0O0.box = b := Option.some.inj (sourceP270L7981S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7981S0O0 p w inside
  · subst k
    have same : P270L7981S1O0.box = b := Option.some.inj (sourceP270L7981S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7981S1O0 p w inside
  · subst k
    have same : P270L7983S0O0.box = b := Option.some.inj (sourceP270L7983S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7983S0O0 p w inside
  · subst k
    have same : P270L7983S1O0.box = b := Option.some.inj (sourceP270L7983S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0019.rowP270L7983S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0019
