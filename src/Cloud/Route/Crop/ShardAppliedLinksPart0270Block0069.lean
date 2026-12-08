import Cloud.Route.Crop.AppliedLinksPart0270Block0069
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0069
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,24531,0,0),P270L24531S0O0.box),((270,24531,1,0),P270L24531S1O0.box),((270,24541,3,0),P270L24541S3O0.box),((270,24541,11,0),P270L24541S11O0.box),((270,24541,16,0),P270L24541S16O0.box),((270,24541,17,0),P270L24541S17O0.box),((270,24541,18,0),P270L24541S18O0.box),((270,24541,20,0),P270L24541S20O0.box),((270,24541,23,0),P270L24541S23O0.box),((270,24542,0,0),P270L24542S0O0.box),((270,24542,1,0),P270L24542S1O0.box),((270,25206,0,0),P270L25206S0O0.box),((270,25227,0,0),P270L25227S0O0.box),((270,25354,0,0),P270L25354S0O0.box),((270,25354,4,0),P270L25354S4O0.box),((270,25354,5,0),P270L25354S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L24531S0O0 : source (270,24531,0,0) = some P270L24531S0O0.box := by decide +kernel
theorem sourceP270L24531S1O0 : source (270,24531,1,0) = some P270L24531S1O0.box := by decide +kernel
theorem sourceP270L24541S3O0 : source (270,24541,3,0) = some P270L24541S3O0.box := by decide +kernel
theorem sourceP270L24541S11O0 : source (270,24541,11,0) = some P270L24541S11O0.box := by decide +kernel
theorem sourceP270L24541S16O0 : source (270,24541,16,0) = some P270L24541S16O0.box := by decide +kernel
theorem sourceP270L24541S17O0 : source (270,24541,17,0) = some P270L24541S17O0.box := by decide +kernel
theorem sourceP270L24541S18O0 : source (270,24541,18,0) = some P270L24541S18O0.box := by decide +kernel
theorem sourceP270L24541S20O0 : source (270,24541,20,0) = some P270L24541S20O0.box := by decide +kernel
theorem sourceP270L24541S23O0 : source (270,24541,23,0) = some P270L24541S23O0.box := by decide +kernel
theorem sourceP270L24542S0O0 : source (270,24542,0,0) = some P270L24542S0O0.box := by decide +kernel
theorem sourceP270L24542S1O0 : source (270,24542,1,0) = some P270L24542S1O0.box := by decide +kernel
theorem sourceP270L25206S0O0 : source (270,25206,0,0) = some P270L25206S0O0.box := by decide +kernel
theorem sourceP270L25227S0O0 : source (270,25227,0,0) = some P270L25227S0O0.box := by decide +kernel
theorem sourceP270L25354S0O0 : source (270,25354,0,0) = some P270L25354S0O0.box := by decide +kernel
theorem sourceP270L25354S4O0 : source (270,25354,4,0) = some P270L25354S4O0.box := by decide +kernel
theorem sourceP270L25354S5O0 : source (270,25354,5,0) = some P270L25354S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,24531,0,0) ∨ k = (270,24531,1,0) ∨ k = (270,24541,3,0) ∨ k = (270,24541,11,0) ∨ k = (270,24541,16,0) ∨ k = (270,24541,17,0) ∨ k = (270,24541,18,0) ∨ k = (270,24541,20,0) ∨ k = (270,24541,23,0) ∨ k = (270,24542,0,0) ∨ k = (270,24542,1,0) ∨ k = (270,25206,0,0) ∨ k = (270,25227,0,0) ∨ k = (270,25354,0,0) ∨ k = (270,25354,4,0) ∨ k = (270,25354,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L24531S0O0.box = b := Option.some.inj (sourceP270L24531S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24531S0O0 p w inside
  · subst k
    have same : P270L24531S1O0.box = b := Option.some.inj (sourceP270L24531S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24531S1O0 p w inside
  · subst k
    have same : P270L24541S3O0.box = b := Option.some.inj (sourceP270L24541S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24541S3O0 p w inside
  · subst k
    have same : P270L24541S11O0.box = b := Option.some.inj (sourceP270L24541S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24541S11O0 p w inside
  · subst k
    have same : P270L24541S16O0.box = b := Option.some.inj (sourceP270L24541S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24541S16O0 p w inside
  · subst k
    have same : P270L24541S17O0.box = b := Option.some.inj (sourceP270L24541S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24541S17O0 p w inside
  · subst k
    have same : P270L24541S18O0.box = b := Option.some.inj (sourceP270L24541S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24541S18O0 p w inside
  · subst k
    have same : P270L24541S20O0.box = b := Option.some.inj (sourceP270L24541S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24541S20O0 p w inside
  · subst k
    have same : P270L24541S23O0.box = b := Option.some.inj (sourceP270L24541S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24541S23O0 p w inside
  · subst k
    have same : P270L24542S0O0.box = b := Option.some.inj (sourceP270L24542S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24542S0O0 p w inside
  · subst k
    have same : P270L24542S1O0.box = b := Option.some.inj (sourceP270L24542S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L24542S1O0 p w inside
  · subst k
    have same : P270L25206S0O0.box = b := Option.some.inj (sourceP270L25206S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L25206S0O0 p w inside
  · subst k
    have same : P270L25227S0O0.box = b := Option.some.inj (sourceP270L25227S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L25227S0O0 p w inside
  · subst k
    have same : P270L25354S0O0.box = b := Option.some.inj (sourceP270L25354S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L25354S0O0 p w inside
  · subst k
    have same : P270L25354S4O0.box = b := Option.some.inj (sourceP270L25354S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L25354S4O0 p w inside
  · subst k
    have same : P270L25354S5O0.box = b := Option.some.inj (sourceP270L25354S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0069.rowP270L25354S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0069
