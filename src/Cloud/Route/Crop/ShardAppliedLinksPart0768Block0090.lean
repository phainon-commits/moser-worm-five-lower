import Cloud.Route.Crop.AppliedLinksPart0768Block0090
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0090
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27231,4,0),P768L27231S4O0.box),((768,27231,5,0),P768L27231S5O0.box),((768,27259,3,0),P768L27259S3O0.box),((768,27283,0,0),P768L27283S0O0.box),((768,27283,1,0),P768L27283S1O0.box),((768,27283,2,0),P768L27283S2O0.box),((768,27283,3,0),P768L27283S3O0.box),((768,27283,4,0),P768L27283S4O0.box),((768,27305,0,0),P768L27305S0O0.box),((768,27306,0,0),P768L27306S0O0.box),((768,27306,1,0),P768L27306S1O0.box),((768,27306,2,0),P768L27306S2O0.box),((768,27306,3,0),P768L27306S3O0.box),((768,27306,4,0),P768L27306S4O0.box),((768,27306,5,0),P768L27306S5O0.box),((768,27318,1,0),P768L27318S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27231S4O0 : source (768,27231,4,0) = some P768L27231S4O0.box := by decide +kernel
theorem sourceP768L27231S5O0 : source (768,27231,5,0) = some P768L27231S5O0.box := by decide +kernel
theorem sourceP768L27259S3O0 : source (768,27259,3,0) = some P768L27259S3O0.box := by decide +kernel
theorem sourceP768L27283S0O0 : source (768,27283,0,0) = some P768L27283S0O0.box := by decide +kernel
theorem sourceP768L27283S1O0 : source (768,27283,1,0) = some P768L27283S1O0.box := by decide +kernel
theorem sourceP768L27283S2O0 : source (768,27283,2,0) = some P768L27283S2O0.box := by decide +kernel
theorem sourceP768L27283S3O0 : source (768,27283,3,0) = some P768L27283S3O0.box := by decide +kernel
theorem sourceP768L27283S4O0 : source (768,27283,4,0) = some P768L27283S4O0.box := by decide +kernel
theorem sourceP768L27305S0O0 : source (768,27305,0,0) = some P768L27305S0O0.box := by decide +kernel
theorem sourceP768L27306S0O0 : source (768,27306,0,0) = some P768L27306S0O0.box := by decide +kernel
theorem sourceP768L27306S1O0 : source (768,27306,1,0) = some P768L27306S1O0.box := by decide +kernel
theorem sourceP768L27306S2O0 : source (768,27306,2,0) = some P768L27306S2O0.box := by decide +kernel
theorem sourceP768L27306S3O0 : source (768,27306,3,0) = some P768L27306S3O0.box := by decide +kernel
theorem sourceP768L27306S4O0 : source (768,27306,4,0) = some P768L27306S4O0.box := by decide +kernel
theorem sourceP768L27306S5O0 : source (768,27306,5,0) = some P768L27306S5O0.box := by decide +kernel
theorem sourceP768L27318S1O0 : source (768,27318,1,0) = some P768L27318S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27231,4,0) ∨ k = (768,27231,5,0) ∨ k = (768,27259,3,0) ∨ k = (768,27283,0,0) ∨ k = (768,27283,1,0) ∨ k = (768,27283,2,0) ∨ k = (768,27283,3,0) ∨ k = (768,27283,4,0) ∨ k = (768,27305,0,0) ∨ k = (768,27306,0,0) ∨ k = (768,27306,1,0) ∨ k = (768,27306,2,0) ∨ k = (768,27306,3,0) ∨ k = (768,27306,4,0) ∨ k = (768,27306,5,0) ∨ k = (768,27318,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27231S4O0.box = b := Option.some.inj (sourceP768L27231S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27231S4O0 p w inside
  · subst k
    have same : P768L27231S5O0.box = b := Option.some.inj (sourceP768L27231S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27231S5O0 p w inside
  · subst k
    have same : P768L27259S3O0.box = b := Option.some.inj (sourceP768L27259S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27259S3O0 p w inside
  · subst k
    have same : P768L27283S0O0.box = b := Option.some.inj (sourceP768L27283S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27283S0O0 p w inside
  · subst k
    have same : P768L27283S1O0.box = b := Option.some.inj (sourceP768L27283S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27283S1O0 p w inside
  · subst k
    have same : P768L27283S2O0.box = b := Option.some.inj (sourceP768L27283S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27283S2O0 p w inside
  · subst k
    have same : P768L27283S3O0.box = b := Option.some.inj (sourceP768L27283S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27283S3O0 p w inside
  · subst k
    have same : P768L27283S4O0.box = b := Option.some.inj (sourceP768L27283S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27283S4O0 p w inside
  · subst k
    have same : P768L27305S0O0.box = b := Option.some.inj (sourceP768L27305S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27305S0O0 p w inside
  · subst k
    have same : P768L27306S0O0.box = b := Option.some.inj (sourceP768L27306S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27306S0O0 p w inside
  · subst k
    have same : P768L27306S1O0.box = b := Option.some.inj (sourceP768L27306S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27306S1O0 p w inside
  · subst k
    have same : P768L27306S2O0.box = b := Option.some.inj (sourceP768L27306S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27306S2O0 p w inside
  · subst k
    have same : P768L27306S3O0.box = b := Option.some.inj (sourceP768L27306S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27306S3O0 p w inside
  · subst k
    have same : P768L27306S4O0.box = b := Option.some.inj (sourceP768L27306S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27306S4O0 p w inside
  · subst k
    have same : P768L27306S5O0.box = b := Option.some.inj (sourceP768L27306S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27306S5O0 p w inside
  · subst k
    have same : P768L27318S1O0.box = b := Option.some.inj (sourceP768L27318S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0090.rowP768L27318S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0090
