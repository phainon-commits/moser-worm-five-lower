import Cloud.Route.Crop.AppliedLinksPart0115Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0115Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((115,62,0,0),P115L62S0O0.box),((115,62,1,0),P115L62S1O0.box),((115,62,2,0),P115L62S2O0.box),((115,62,3,0),P115L62S3O0.box),((115,79,0,0),P115L79S0O0.box),((115,79,2,0),P115L79S2O0.box),((115,79,3,0),P115L79S3O0.box),((115,79,4,0),P115L79S4O0.box),((115,79,7,0),P115L79S7O0.box),((115,79,8,0),P115L79S8O0.box),((115,96,0,0),P115L96S0O0.box),((115,111,0,0),P115L111S0O0.box),((115,111,1,0),P115L111S1O0.box),((115,111,2,0),P115L111S2O0.box),((115,111,3,0),P115L111S3O0.box),((115,354,0,0),P115L354S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP115L62S0O0 : source (115,62,0,0) = some P115L62S0O0.box := by decide +kernel
theorem sourceP115L62S1O0 : source (115,62,1,0) = some P115L62S1O0.box := by decide +kernel
theorem sourceP115L62S2O0 : source (115,62,2,0) = some P115L62S2O0.box := by decide +kernel
theorem sourceP115L62S3O0 : source (115,62,3,0) = some P115L62S3O0.box := by decide +kernel
theorem sourceP115L79S0O0 : source (115,79,0,0) = some P115L79S0O0.box := by decide +kernel
theorem sourceP115L79S2O0 : source (115,79,2,0) = some P115L79S2O0.box := by decide +kernel
theorem sourceP115L79S3O0 : source (115,79,3,0) = some P115L79S3O0.box := by decide +kernel
theorem sourceP115L79S4O0 : source (115,79,4,0) = some P115L79S4O0.box := by decide +kernel
theorem sourceP115L79S7O0 : source (115,79,7,0) = some P115L79S7O0.box := by decide +kernel
theorem sourceP115L79S8O0 : source (115,79,8,0) = some P115L79S8O0.box := by decide +kernel
theorem sourceP115L96S0O0 : source (115,96,0,0) = some P115L96S0O0.box := by decide +kernel
theorem sourceP115L111S0O0 : source (115,111,0,0) = some P115L111S0O0.box := by decide +kernel
theorem sourceP115L111S1O0 : source (115,111,1,0) = some P115L111S1O0.box := by decide +kernel
theorem sourceP115L111S2O0 : source (115,111,2,0) = some P115L111S2O0.box := by decide +kernel
theorem sourceP115L111S3O0 : source (115,111,3,0) = some P115L111S3O0.box := by decide +kernel
theorem sourceP115L354S0O0 : source (115,354,0,0) = some P115L354S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (115,62,0,0) ∨ k = (115,62,1,0) ∨ k = (115,62,2,0) ∨ k = (115,62,3,0) ∨ k = (115,79,0,0) ∨ k = (115,79,2,0) ∨ k = (115,79,3,0) ∨ k = (115,79,4,0) ∨ k = (115,79,7,0) ∨ k = (115,79,8,0) ∨ k = (115,96,0,0) ∨ k = (115,111,0,0) ∨ k = (115,111,1,0) ∨ k = (115,111,2,0) ∨ k = (115,111,3,0) ∨ k = (115,354,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0115.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P115L62S0O0.box = b := Option.some.inj (sourceP115L62S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L62S0O0 p w inside
  · subst k
    have same : P115L62S1O0.box = b := Option.some.inj (sourceP115L62S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L62S1O0 p w inside
  · subst k
    have same : P115L62S2O0.box = b := Option.some.inj (sourceP115L62S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L62S2O0 p w inside
  · subst k
    have same : P115L62S3O0.box = b := Option.some.inj (sourceP115L62S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L62S3O0 p w inside
  · subst k
    have same : P115L79S0O0.box = b := Option.some.inj (sourceP115L79S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L79S0O0 p w inside
  · subst k
    have same : P115L79S2O0.box = b := Option.some.inj (sourceP115L79S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L79S2O0 p w inside
  · subst k
    have same : P115L79S3O0.box = b := Option.some.inj (sourceP115L79S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L79S3O0 p w inside
  · subst k
    have same : P115L79S4O0.box = b := Option.some.inj (sourceP115L79S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L79S4O0 p w inside
  · subst k
    have same : P115L79S7O0.box = b := Option.some.inj (sourceP115L79S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L79S7O0 p w inside
  · subst k
    have same : P115L79S8O0.box = b := Option.some.inj (sourceP115L79S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L79S8O0 p w inside
  · subst k
    have same : P115L96S0O0.box = b := Option.some.inj (sourceP115L96S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L96S0O0 p w inside
  · subst k
    have same : P115L111S0O0.box = b := Option.some.inj (sourceP115L111S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L111S0O0 p w inside
  · subst k
    have same : P115L111S1O0.box = b := Option.some.inj (sourceP115L111S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L111S1O0 p w inside
  · subst k
    have same : P115L111S2O0.box = b := Option.some.inj (sourceP115L111S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L111S2O0 p w inside
  · subst k
    have same : P115L111S3O0.box = b := Option.some.inj (sourceP115L111S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L111S3O0 p w inside
  · subst k
    have same : P115L354S0O0.box = b := Option.some.inj (sourceP115L354S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0000.rowP115L354S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0115Block0000
