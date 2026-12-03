import Cloud.Route.Crop.AppliedLinksPart0848Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,612,1,0),P848L612S1O0.box),((848,622,2,0),P848L622S2O0.box),((848,664,2,0),P848L664S2O0.box),((848,687,0,0),P848L687S0O0.box),((848,687,3,0),P848L687S3O0.box),((848,695,4,0),P848L695S4O0.box),((848,722,4,0),P848L722S4O0.box),((848,730,4,0),P848L730S4O0.box),((848,759,9,0),P848L759S9O0.box),((848,762,5,0),P848L762S5O0.box),((848,762,11,0),P848L762S11O0.box),((848,766,1,0),P848L766S1O0.box),((848,778,1,0),P848L778S1O0.box),((848,783,2,0),P848L783S2O0.box),((848,789,3,0),P848L789S3O0.box),((848,794,1,0),P848L794S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L612S1O0 : source (848,612,1,0) = some P848L612S1O0.box := by decide +kernel
theorem sourceP848L622S2O0 : source (848,622,2,0) = some P848L622S2O0.box := by decide +kernel
theorem sourceP848L664S2O0 : source (848,664,2,0) = some P848L664S2O0.box := by decide +kernel
theorem sourceP848L687S0O0 : source (848,687,0,0) = some P848L687S0O0.box := by decide +kernel
theorem sourceP848L687S3O0 : source (848,687,3,0) = some P848L687S3O0.box := by decide +kernel
theorem sourceP848L695S4O0 : source (848,695,4,0) = some P848L695S4O0.box := by decide +kernel
theorem sourceP848L722S4O0 : source (848,722,4,0) = some P848L722S4O0.box := by decide +kernel
theorem sourceP848L730S4O0 : source (848,730,4,0) = some P848L730S4O0.box := by decide +kernel
theorem sourceP848L759S9O0 : source (848,759,9,0) = some P848L759S9O0.box := by decide +kernel
theorem sourceP848L762S5O0 : source (848,762,5,0) = some P848L762S5O0.box := by decide +kernel
theorem sourceP848L762S11O0 : source (848,762,11,0) = some P848L762S11O0.box := by decide +kernel
theorem sourceP848L766S1O0 : source (848,766,1,0) = some P848L766S1O0.box := by decide +kernel
theorem sourceP848L778S1O0 : source (848,778,1,0) = some P848L778S1O0.box := by decide +kernel
theorem sourceP848L783S2O0 : source (848,783,2,0) = some P848L783S2O0.box := by decide +kernel
theorem sourceP848L789S3O0 : source (848,789,3,0) = some P848L789S3O0.box := by decide +kernel
theorem sourceP848L794S1O0 : source (848,794,1,0) = some P848L794S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,612,1,0) ∨ k = (848,622,2,0) ∨ k = (848,664,2,0) ∨ k = (848,687,0,0) ∨ k = (848,687,3,0) ∨ k = (848,695,4,0) ∨ k = (848,722,4,0) ∨ k = (848,730,4,0) ∨ k = (848,759,9,0) ∨ k = (848,762,5,0) ∨ k = (848,762,11,0) ∨ k = (848,766,1,0) ∨ k = (848,778,1,0) ∨ k = (848,783,2,0) ∨ k = (848,789,3,0) ∨ k = (848,794,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L612S1O0.box = b := Option.some.inj (sourceP848L612S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L612S1O0 p w inside
  · subst k
    have same : P848L622S2O0.box = b := Option.some.inj (sourceP848L622S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L622S2O0 p w inside
  · subst k
    have same : P848L664S2O0.box = b := Option.some.inj (sourceP848L664S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L664S2O0 p w inside
  · subst k
    have same : P848L687S0O0.box = b := Option.some.inj (sourceP848L687S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L687S0O0 p w inside
  · subst k
    have same : P848L687S3O0.box = b := Option.some.inj (sourceP848L687S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L687S3O0 p w inside
  · subst k
    have same : P848L695S4O0.box = b := Option.some.inj (sourceP848L695S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L695S4O0 p w inside
  · subst k
    have same : P848L722S4O0.box = b := Option.some.inj (sourceP848L722S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L722S4O0 p w inside
  · subst k
    have same : P848L730S4O0.box = b := Option.some.inj (sourceP848L730S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L730S4O0 p w inside
  · subst k
    have same : P848L759S9O0.box = b := Option.some.inj (sourceP848L759S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L759S9O0 p w inside
  · subst k
    have same : P848L762S5O0.box = b := Option.some.inj (sourceP848L762S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L762S5O0 p w inside
  · subst k
    have same : P848L762S11O0.box = b := Option.some.inj (sourceP848L762S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L762S11O0 p w inside
  · subst k
    have same : P848L766S1O0.box = b := Option.some.inj (sourceP848L766S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L766S1O0 p w inside
  · subst k
    have same : P848L778S1O0.box = b := Option.some.inj (sourceP848L778S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L778S1O0 p w inside
  · subst k
    have same : P848L783S2O0.box = b := Option.some.inj (sourceP848L783S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L783S2O0 p w inside
  · subst k
    have same : P848L789S3O0.box = b := Option.some.inj (sourceP848L789S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L789S3O0 p w inside
  · subst k
    have same : P848L794S1O0.box = b := Option.some.inj (sourceP848L794S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0002.rowP848L794S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0002
