import Cloud.Route.Crop.AppliedLinksPart0770Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,123,0,0),P770L123S0O0.box),((770,123,1,0),P770L123S1O0.box),((770,381,0,0),P770L381S0O0.box),((770,381,1,0),P770L381S1O0.box),((770,381,4,0),P770L381S4O0.box),((770,382,1,0),P770L382S1O0.box),((770,382,5,0),P770L382S5O0.box),((770,458,0,0),P770L458S0O0.box),((770,629,0,0),P770L629S0O0.box),((770,629,1,0),P770L629S1O0.box),((770,629,4,0),P770L629S4O0.box),((770,629,5,0),P770L629S5O0.box),((770,629,8,0),P770L629S8O0.box),((770,629,9,0),P770L629S9O0.box),((770,629,10,0),P770L629S10O0.box),((770,633,3,0),P770L633S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L123S0O0 : source (770,123,0,0) = some P770L123S0O0.box := by decide +kernel
theorem sourceP770L123S1O0 : source (770,123,1,0) = some P770L123S1O0.box := by decide +kernel
theorem sourceP770L381S0O0 : source (770,381,0,0) = some P770L381S0O0.box := by decide +kernel
theorem sourceP770L381S1O0 : source (770,381,1,0) = some P770L381S1O0.box := by decide +kernel
theorem sourceP770L381S4O0 : source (770,381,4,0) = some P770L381S4O0.box := by decide +kernel
theorem sourceP770L382S1O0 : source (770,382,1,0) = some P770L382S1O0.box := by decide +kernel
theorem sourceP770L382S5O0 : source (770,382,5,0) = some P770L382S5O0.box := by decide +kernel
theorem sourceP770L458S0O0 : source (770,458,0,0) = some P770L458S0O0.box := by decide +kernel
theorem sourceP770L629S0O0 : source (770,629,0,0) = some P770L629S0O0.box := by decide +kernel
theorem sourceP770L629S1O0 : source (770,629,1,0) = some P770L629S1O0.box := by decide +kernel
theorem sourceP770L629S4O0 : source (770,629,4,0) = some P770L629S4O0.box := by decide +kernel
theorem sourceP770L629S5O0 : source (770,629,5,0) = some P770L629S5O0.box := by decide +kernel
theorem sourceP770L629S8O0 : source (770,629,8,0) = some P770L629S8O0.box := by decide +kernel
theorem sourceP770L629S9O0 : source (770,629,9,0) = some P770L629S9O0.box := by decide +kernel
theorem sourceP770L629S10O0 : source (770,629,10,0) = some P770L629S10O0.box := by decide +kernel
theorem sourceP770L633S3O0 : source (770,633,3,0) = some P770L633S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,123,0,0) ∨ k = (770,123,1,0) ∨ k = (770,381,0,0) ∨ k = (770,381,1,0) ∨ k = (770,381,4,0) ∨ k = (770,382,1,0) ∨ k = (770,382,5,0) ∨ k = (770,458,0,0) ∨ k = (770,629,0,0) ∨ k = (770,629,1,0) ∨ k = (770,629,4,0) ∨ k = (770,629,5,0) ∨ k = (770,629,8,0) ∨ k = (770,629,9,0) ∨ k = (770,629,10,0) ∨ k = (770,633,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L123S0O0.box = b := Option.some.inj (sourceP770L123S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L123S0O0 p w inside
  · subst k
    have same : P770L123S1O0.box = b := Option.some.inj (sourceP770L123S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L123S1O0 p w inside
  · subst k
    have same : P770L381S0O0.box = b := Option.some.inj (sourceP770L381S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L381S0O0 p w inside
  · subst k
    have same : P770L381S1O0.box = b := Option.some.inj (sourceP770L381S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L381S1O0 p w inside
  · subst k
    have same : P770L381S4O0.box = b := Option.some.inj (sourceP770L381S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L381S4O0 p w inside
  · subst k
    have same : P770L382S1O0.box = b := Option.some.inj (sourceP770L382S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L382S1O0 p w inside
  · subst k
    have same : P770L382S5O0.box = b := Option.some.inj (sourceP770L382S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L382S5O0 p w inside
  · subst k
    have same : P770L458S0O0.box = b := Option.some.inj (sourceP770L458S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L458S0O0 p w inside
  · subst k
    have same : P770L629S0O0.box = b := Option.some.inj (sourceP770L629S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L629S0O0 p w inside
  · subst k
    have same : P770L629S1O0.box = b := Option.some.inj (sourceP770L629S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L629S1O0 p w inside
  · subst k
    have same : P770L629S4O0.box = b := Option.some.inj (sourceP770L629S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L629S4O0 p w inside
  · subst k
    have same : P770L629S5O0.box = b := Option.some.inj (sourceP770L629S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L629S5O0 p w inside
  · subst k
    have same : P770L629S8O0.box = b := Option.some.inj (sourceP770L629S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L629S8O0 p w inside
  · subst k
    have same : P770L629S9O0.box = b := Option.some.inj (sourceP770L629S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L629S9O0 p w inside
  · subst k
    have same : P770L629S10O0.box = b := Option.some.inj (sourceP770L629S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L629S10O0 p w inside
  · subst k
    have same : P770L633S3O0.box = b := Option.some.inj (sourceP770L633S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0000.rowP770L633S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0000
