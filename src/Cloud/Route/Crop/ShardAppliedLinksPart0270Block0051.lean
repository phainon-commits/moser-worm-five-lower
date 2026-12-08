import Cloud.Route.Crop.AppliedLinksPart0270Block0051
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0051
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,12379,8,0),P270L12379S8O0.box),((270,12379,9,0),P270L12379S9O0.box),((270,12379,10,0),P270L12379S10O0.box),((270,12379,11,0),P270L12379S11O0.box),((270,12379,12,0),P270L12379S12O0.box),((270,12379,13,0),P270L12379S13O0.box),((270,12504,3,0),P270L12504S3O0.box),((270,12567,2,0),P270L12567S2O0.box),((270,12634,0,0),P270L12634S0O0.box),((270,12821,4,0),P270L12821S4O0.box),((270,12976,1,0),P270L12976S1O0.box),((270,12976,2,0),P270L12976S2O0.box),((270,12987,0,0),P270L12987S0O0.box),((270,13544,1,0),P270L13544S1O0.box),((270,13566,0,0),P270L13566S0O0.box),((270,13566,5,0),P270L13566S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L12379S8O0 : source (270,12379,8,0) = some P270L12379S8O0.box := by decide +kernel
theorem sourceP270L12379S9O0 : source (270,12379,9,0) = some P270L12379S9O0.box := by decide +kernel
theorem sourceP270L12379S10O0 : source (270,12379,10,0) = some P270L12379S10O0.box := by decide +kernel
theorem sourceP270L12379S11O0 : source (270,12379,11,0) = some P270L12379S11O0.box := by decide +kernel
theorem sourceP270L12379S12O0 : source (270,12379,12,0) = some P270L12379S12O0.box := by decide +kernel
theorem sourceP270L12379S13O0 : source (270,12379,13,0) = some P270L12379S13O0.box := by decide +kernel
theorem sourceP270L12504S3O0 : source (270,12504,3,0) = some P270L12504S3O0.box := by decide +kernel
theorem sourceP270L12567S2O0 : source (270,12567,2,0) = some P270L12567S2O0.box := by decide +kernel
theorem sourceP270L12634S0O0 : source (270,12634,0,0) = some P270L12634S0O0.box := by decide +kernel
theorem sourceP270L12821S4O0 : source (270,12821,4,0) = some P270L12821S4O0.box := by decide +kernel
theorem sourceP270L12976S1O0 : source (270,12976,1,0) = some P270L12976S1O0.box := by decide +kernel
theorem sourceP270L12976S2O0 : source (270,12976,2,0) = some P270L12976S2O0.box := by decide +kernel
theorem sourceP270L12987S0O0 : source (270,12987,0,0) = some P270L12987S0O0.box := by decide +kernel
theorem sourceP270L13544S1O0 : source (270,13544,1,0) = some P270L13544S1O0.box := by decide +kernel
theorem sourceP270L13566S0O0 : source (270,13566,0,0) = some P270L13566S0O0.box := by decide +kernel
theorem sourceP270L13566S5O0 : source (270,13566,5,0) = some P270L13566S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,12379,8,0) ∨ k = (270,12379,9,0) ∨ k = (270,12379,10,0) ∨ k = (270,12379,11,0) ∨ k = (270,12379,12,0) ∨ k = (270,12379,13,0) ∨ k = (270,12504,3,0) ∨ k = (270,12567,2,0) ∨ k = (270,12634,0,0) ∨ k = (270,12821,4,0) ∨ k = (270,12976,1,0) ∨ k = (270,12976,2,0) ∨ k = (270,12987,0,0) ∨ k = (270,13544,1,0) ∨ k = (270,13566,0,0) ∨ k = (270,13566,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L12379S8O0.box = b := Option.some.inj (sourceP270L12379S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12379S8O0 p w inside
  · subst k
    have same : P270L12379S9O0.box = b := Option.some.inj (sourceP270L12379S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12379S9O0 p w inside
  · subst k
    have same : P270L12379S10O0.box = b := Option.some.inj (sourceP270L12379S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12379S10O0 p w inside
  · subst k
    have same : P270L12379S11O0.box = b := Option.some.inj (sourceP270L12379S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12379S11O0 p w inside
  · subst k
    have same : P270L12379S12O0.box = b := Option.some.inj (sourceP270L12379S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12379S12O0 p w inside
  · subst k
    have same : P270L12379S13O0.box = b := Option.some.inj (sourceP270L12379S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12379S13O0 p w inside
  · subst k
    have same : P270L12504S3O0.box = b := Option.some.inj (sourceP270L12504S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12504S3O0 p w inside
  · subst k
    have same : P270L12567S2O0.box = b := Option.some.inj (sourceP270L12567S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12567S2O0 p w inside
  · subst k
    have same : P270L12634S0O0.box = b := Option.some.inj (sourceP270L12634S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12634S0O0 p w inside
  · subst k
    have same : P270L12821S4O0.box = b := Option.some.inj (sourceP270L12821S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12821S4O0 p w inside
  · subst k
    have same : P270L12976S1O0.box = b := Option.some.inj (sourceP270L12976S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12976S1O0 p w inside
  · subst k
    have same : P270L12976S2O0.box = b := Option.some.inj (sourceP270L12976S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12976S2O0 p w inside
  · subst k
    have same : P270L12987S0O0.box = b := Option.some.inj (sourceP270L12987S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L12987S0O0 p w inside
  · subst k
    have same : P270L13544S1O0.box = b := Option.some.inj (sourceP270L13544S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L13544S1O0 p w inside
  · subst k
    have same : P270L13566S0O0.box = b := Option.some.inj (sourceP270L13566S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L13566S0O0 p w inside
  · subst k
    have same : P270L13566S5O0.box = b := Option.some.inj (sourceP270L13566S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0051.rowP270L13566S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0051
