import Cloud.Route.Crop.AppliedLinksPart0225Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0225Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((225,319,6,0),P225L319S6O0.box),((225,319,7,0),P225L319S7O0.box),((225,319,8,0),P225L319S8O0.box),((225,319,16,0),P225L319S16O0.box),((225,323,0,0),P225L323S0O0.box),((225,366,1,0),P225L366S1O0.box),((225,366,3,0),P225L366S3O0.box),((225,366,5,0),P225L366S5O0.box),((225,373,1,0),P225L373S1O0.box),((225,381,0,0),P225L381S0O0.box),((225,381,1,0),P225L381S1O0.box),((225,381,2,0),P225L381S2O0.box),((225,381,6,0),P225L381S6O0.box),((225,402,0,0),P225L402S0O0.box),((225,402,1,0),P225L402S1O0.box),((225,402,5,0),P225L402S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP225L319S6O0 : source (225,319,6,0) = some P225L319S6O0.box := by decide +kernel
theorem sourceP225L319S7O0 : source (225,319,7,0) = some P225L319S7O0.box := by decide +kernel
theorem sourceP225L319S8O0 : source (225,319,8,0) = some P225L319S8O0.box := by decide +kernel
theorem sourceP225L319S16O0 : source (225,319,16,0) = some P225L319S16O0.box := by decide +kernel
theorem sourceP225L323S0O0 : source (225,323,0,0) = some P225L323S0O0.box := by decide +kernel
theorem sourceP225L366S1O0 : source (225,366,1,0) = some P225L366S1O0.box := by decide +kernel
theorem sourceP225L366S3O0 : source (225,366,3,0) = some P225L366S3O0.box := by decide +kernel
theorem sourceP225L366S5O0 : source (225,366,5,0) = some P225L366S5O0.box := by decide +kernel
theorem sourceP225L373S1O0 : source (225,373,1,0) = some P225L373S1O0.box := by decide +kernel
theorem sourceP225L381S0O0 : source (225,381,0,0) = some P225L381S0O0.box := by decide +kernel
theorem sourceP225L381S1O0 : source (225,381,1,0) = some P225L381S1O0.box := by decide +kernel
theorem sourceP225L381S2O0 : source (225,381,2,0) = some P225L381S2O0.box := by decide +kernel
theorem sourceP225L381S6O0 : source (225,381,6,0) = some P225L381S6O0.box := by decide +kernel
theorem sourceP225L402S0O0 : source (225,402,0,0) = some P225L402S0O0.box := by decide +kernel
theorem sourceP225L402S1O0 : source (225,402,1,0) = some P225L402S1O0.box := by decide +kernel
theorem sourceP225L402S5O0 : source (225,402,5,0) = some P225L402S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (225,319,6,0) ∨ k = (225,319,7,0) ∨ k = (225,319,8,0) ∨ k = (225,319,16,0) ∨ k = (225,323,0,0) ∨ k = (225,366,1,0) ∨ k = (225,366,3,0) ∨ k = (225,366,5,0) ∨ k = (225,373,1,0) ∨ k = (225,381,0,0) ∨ k = (225,381,1,0) ∨ k = (225,381,2,0) ∨ k = (225,381,6,0) ∨ k = (225,402,0,0) ∨ k = (225,402,1,0) ∨ k = (225,402,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0225.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P225L319S6O0.box = b := Option.some.inj (sourceP225L319S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L319S6O0 p w inside
  · subst k
    have same : P225L319S7O0.box = b := Option.some.inj (sourceP225L319S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L319S7O0 p w inside
  · subst k
    have same : P225L319S8O0.box = b := Option.some.inj (sourceP225L319S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L319S8O0 p w inside
  · subst k
    have same : P225L319S16O0.box = b := Option.some.inj (sourceP225L319S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L319S16O0 p w inside
  · subst k
    have same : P225L323S0O0.box = b := Option.some.inj (sourceP225L323S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L323S0O0 p w inside
  · subst k
    have same : P225L366S1O0.box = b := Option.some.inj (sourceP225L366S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L366S1O0 p w inside
  · subst k
    have same : P225L366S3O0.box = b := Option.some.inj (sourceP225L366S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L366S3O0 p w inside
  · subst k
    have same : P225L366S5O0.box = b := Option.some.inj (sourceP225L366S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L366S5O0 p w inside
  · subst k
    have same : P225L373S1O0.box = b := Option.some.inj (sourceP225L373S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L373S1O0 p w inside
  · subst k
    have same : P225L381S0O0.box = b := Option.some.inj (sourceP225L381S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L381S0O0 p w inside
  · subst k
    have same : P225L381S1O0.box = b := Option.some.inj (sourceP225L381S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L381S1O0 p w inside
  · subst k
    have same : P225L381S2O0.box = b := Option.some.inj (sourceP225L381S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L381S2O0 p w inside
  · subst k
    have same : P225L381S6O0.box = b := Option.some.inj (sourceP225L381S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L381S6O0 p w inside
  · subst k
    have same : P225L402S0O0.box = b := Option.some.inj (sourceP225L402S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L402S0O0 p w inside
  · subst k
    have same : P225L402S1O0.box = b := Option.some.inj (sourceP225L402S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L402S1O0 p w inside
  · subst k
    have same : P225L402S5O0.box = b := Option.some.inj (sourceP225L402S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0004.rowP225L402S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0225Block0004
