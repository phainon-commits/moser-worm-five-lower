import Cloud.Route.Crop.AppliedLinksPart0770Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,4975,1,0),P770L4975S1O0.box),((770,4975,4,0),P770L4975S4O0.box),((770,4977,4,0),P770L4977S4O0.box),((770,4977,5,0),P770L4977S5O0.box),((770,4980,2,0),P770L4980S2O0.box),((770,4980,3,0),P770L4980S3O0.box),((770,4980,4,0),P770L4980S4O0.box),((770,4981,2,0),P770L4981S2O0.box),((770,4981,3,0),P770L4981S3O0.box),((770,4981,4,0),P770L4981S4O0.box),((770,4981,7,0),P770L4981S7O0.box),((770,4981,8,0),P770L4981S8O0.box),((770,4983,2,0),P770L4983S2O0.box),((770,4983,3,0),P770L4983S3O0.box),((770,4983,8,0),P770L4983S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L4975S1O0 : source (770,4975,1,0) = some P770L4975S1O0.box := by decide +kernel
theorem sourceP770L4975S4O0 : source (770,4975,4,0) = some P770L4975S4O0.box := by decide +kernel
theorem sourceP770L4977S4O0 : source (770,4977,4,0) = some P770L4977S4O0.box := by decide +kernel
theorem sourceP770L4977S5O0 : source (770,4977,5,0) = some P770L4977S5O0.box := by decide +kernel
theorem sourceP770L4980S2O0 : source (770,4980,2,0) = some P770L4980S2O0.box := by decide +kernel
theorem sourceP770L4980S3O0 : source (770,4980,3,0) = some P770L4980S3O0.box := by decide +kernel
theorem sourceP770L4980S4O0 : source (770,4980,4,0) = some P770L4980S4O0.box := by decide +kernel
theorem sourceP770L4981S2O0 : source (770,4981,2,0) = some P770L4981S2O0.box := by decide +kernel
theorem sourceP770L4981S3O0 : source (770,4981,3,0) = some P770L4981S3O0.box := by decide +kernel
theorem sourceP770L4981S4O0 : source (770,4981,4,0) = some P770L4981S4O0.box := by decide +kernel
theorem sourceP770L4981S7O0 : source (770,4981,7,0) = some P770L4981S7O0.box := by decide +kernel
theorem sourceP770L4981S8O0 : source (770,4981,8,0) = some P770L4981S8O0.box := by decide +kernel
theorem sourceP770L4983S2O0 : source (770,4983,2,0) = some P770L4983S2O0.box := by decide +kernel
theorem sourceP770L4983S3O0 : source (770,4983,3,0) = some P770L4983S3O0.box := by decide +kernel
theorem sourceP770L4983S8O0 : source (770,4983,8,0) = some P770L4983S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,4975,1,0) ∨ k = (770,4975,4,0) ∨ k = (770,4977,4,0) ∨ k = (770,4977,5,0) ∨ k = (770,4980,2,0) ∨ k = (770,4980,3,0) ∨ k = (770,4980,4,0) ∨ k = (770,4981,2,0) ∨ k = (770,4981,3,0) ∨ k = (770,4981,4,0) ∨ k = (770,4981,7,0) ∨ k = (770,4981,8,0) ∨ k = (770,4983,2,0) ∨ k = (770,4983,3,0) ∨ k = (770,4983,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · subst k
    have same : P770L4975S1O0.box = b := Option.some.inj (sourceP770L4975S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4975S1O0 p w inside
  · subst k
    have same : P770L4975S4O0.box = b := Option.some.inj (sourceP770L4975S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4975S4O0 p w inside
  · subst k
    have same : P770L4977S4O0.box = b := Option.some.inj (sourceP770L4977S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4977S4O0 p w inside
  · subst k
    have same : P770L4977S5O0.box = b := Option.some.inj (sourceP770L4977S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4977S5O0 p w inside
  · subst k
    have same : P770L4980S2O0.box = b := Option.some.inj (sourceP770L4980S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4980S2O0 p w inside
  · subst k
    have same : P770L4980S3O0.box = b := Option.some.inj (sourceP770L4980S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4980S3O0 p w inside
  · subst k
    have same : P770L4980S4O0.box = b := Option.some.inj (sourceP770L4980S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4980S4O0 p w inside
  · subst k
    have same : P770L4981S2O0.box = b := Option.some.inj (sourceP770L4981S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4981S2O0 p w inside
  · subst k
    have same : P770L4981S3O0.box = b := Option.some.inj (sourceP770L4981S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4981S3O0 p w inside
  · subst k
    have same : P770L4981S4O0.box = b := Option.some.inj (sourceP770L4981S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4981S4O0 p w inside
  · subst k
    have same : P770L4981S7O0.box = b := Option.some.inj (sourceP770L4981S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4981S7O0 p w inside
  · subst k
    have same : P770L4981S8O0.box = b := Option.some.inj (sourceP770L4981S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4981S8O0 p w inside
  · subst k
    have same : P770L4983S2O0.box = b := Option.some.inj (sourceP770L4983S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4983S2O0 p w inside
  · subst k
    have same : P770L4983S3O0.box = b := Option.some.inj (sourceP770L4983S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4983S3O0 p w inside
  · subst k
    have same : P770L4983S8O0.box = b := Option.some.inj (sourceP770L4983S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0011.rowP770L4983S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0011
