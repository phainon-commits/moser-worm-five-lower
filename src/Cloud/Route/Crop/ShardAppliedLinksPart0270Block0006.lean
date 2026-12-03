import Cloud.Route.Crop.AppliedLinksPart0270Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,6061,1,0),P270L6061S1O0.box),((270,6061,2,0),P270L6061S2O0.box),((270,6492,0,0),P270L6492S0O0.box),((270,6492,1,0),P270L6492S1O0.box),((270,6492,2,0),P270L6492S2O0.box),((270,6501,0,0),P270L6501S0O0.box),((270,6501,1,0),P270L6501S1O0.box),((270,6633,0,0),P270L6633S0O0.box),((270,6633,1,0),P270L6633S1O0.box),((270,6633,2,0),P270L6633S2O0.box),((270,6633,3,0),P270L6633S3O0.box),((270,7606,0,0),P270L7606S0O0.box),((270,7606,1,0),P270L7606S1O0.box),((270,7606,2,0),P270L7606S2O0.box),((270,7609,0,0),P270L7609S0O0.box),((270,7611,0,0),P270L7611S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L6061S1O0 : source (270,6061,1,0) = some P270L6061S1O0.box := by decide +kernel
theorem sourceP270L6061S2O0 : source (270,6061,2,0) = some P270L6061S2O0.box := by decide +kernel
theorem sourceP270L6492S0O0 : source (270,6492,0,0) = some P270L6492S0O0.box := by decide +kernel
theorem sourceP270L6492S1O0 : source (270,6492,1,0) = some P270L6492S1O0.box := by decide +kernel
theorem sourceP270L6492S2O0 : source (270,6492,2,0) = some P270L6492S2O0.box := by decide +kernel
theorem sourceP270L6501S0O0 : source (270,6501,0,0) = some P270L6501S0O0.box := by decide +kernel
theorem sourceP270L6501S1O0 : source (270,6501,1,0) = some P270L6501S1O0.box := by decide +kernel
theorem sourceP270L6633S0O0 : source (270,6633,0,0) = some P270L6633S0O0.box := by decide +kernel
theorem sourceP270L6633S1O0 : source (270,6633,1,0) = some P270L6633S1O0.box := by decide +kernel
theorem sourceP270L6633S2O0 : source (270,6633,2,0) = some P270L6633S2O0.box := by decide +kernel
theorem sourceP270L6633S3O0 : source (270,6633,3,0) = some P270L6633S3O0.box := by decide +kernel
theorem sourceP270L7606S0O0 : source (270,7606,0,0) = some P270L7606S0O0.box := by decide +kernel
theorem sourceP270L7606S1O0 : source (270,7606,1,0) = some P270L7606S1O0.box := by decide +kernel
theorem sourceP270L7606S2O0 : source (270,7606,2,0) = some P270L7606S2O0.box := by decide +kernel
theorem sourceP270L7609S0O0 : source (270,7609,0,0) = some P270L7609S0O0.box := by decide +kernel
theorem sourceP270L7611S0O0 : source (270,7611,0,0) = some P270L7611S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,6061,1,0) ∨ k = (270,6061,2,0) ∨ k = (270,6492,0,0) ∨ k = (270,6492,1,0) ∨ k = (270,6492,2,0) ∨ k = (270,6501,0,0) ∨ k = (270,6501,1,0) ∨ k = (270,6633,0,0) ∨ k = (270,6633,1,0) ∨ k = (270,6633,2,0) ∨ k = (270,6633,3,0) ∨ k = (270,7606,0,0) ∨ k = (270,7606,1,0) ∨ k = (270,7606,2,0) ∨ k = (270,7609,0,0) ∨ k = (270,7611,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L6061S1O0.box = b := Option.some.inj (sourceP270L6061S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6061S1O0 p w inside
  · subst k
    have same : P270L6061S2O0.box = b := Option.some.inj (sourceP270L6061S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6061S2O0 p w inside
  · subst k
    have same : P270L6492S0O0.box = b := Option.some.inj (sourceP270L6492S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6492S0O0 p w inside
  · subst k
    have same : P270L6492S1O0.box = b := Option.some.inj (sourceP270L6492S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6492S1O0 p w inside
  · subst k
    have same : P270L6492S2O0.box = b := Option.some.inj (sourceP270L6492S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6492S2O0 p w inside
  · subst k
    have same : P270L6501S0O0.box = b := Option.some.inj (sourceP270L6501S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6501S0O0 p w inside
  · subst k
    have same : P270L6501S1O0.box = b := Option.some.inj (sourceP270L6501S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6501S1O0 p w inside
  · subst k
    have same : P270L6633S0O0.box = b := Option.some.inj (sourceP270L6633S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6633S0O0 p w inside
  · subst k
    have same : P270L6633S1O0.box = b := Option.some.inj (sourceP270L6633S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6633S1O0 p w inside
  · subst k
    have same : P270L6633S2O0.box = b := Option.some.inj (sourceP270L6633S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6633S2O0 p w inside
  · subst k
    have same : P270L6633S3O0.box = b := Option.some.inj (sourceP270L6633S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L6633S3O0 p w inside
  · subst k
    have same : P270L7606S0O0.box = b := Option.some.inj (sourceP270L7606S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L7606S0O0 p w inside
  · subst k
    have same : P270L7606S1O0.box = b := Option.some.inj (sourceP270L7606S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L7606S1O0 p w inside
  · subst k
    have same : P270L7606S2O0.box = b := Option.some.inj (sourceP270L7606S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L7606S2O0 p w inside
  · subst k
    have same : P270L7609S0O0.box = b := Option.some.inj (sourceP270L7609S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L7609S0O0 p w inside
  · subst k
    have same : P270L7611S0O0.box = b := Option.some.inj (sourceP270L7611S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0006.rowP270L7611S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0006
