import Cloud.Route.Crop.AppliedLinksPart0270Block0048
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0048
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,10088,18,0),P270L10088S18O0.box),((270,10088,19,0),P270L10088S19O0.box),((270,10088,21,0),P270L10088S21O0.box),((270,10088,32,0),P270L10088S32O0.box),((270,10089,4,0),P270L10089S4O0.box),((270,10089,5,0),P270L10089S5O0.box),((270,10099,0,0),P270L10099S0O0.box),((270,10100,0,0),P270L10100S0O0.box),((270,10100,1,0),P270L10100S1O0.box),((270,10125,0,0),P270L10125S0O0.box),((270,10126,4,0),P270L10126S4O0.box),((270,10126,5,0),P270L10126S5O0.box),((270,10126,6,0),P270L10126S6O0.box),((270,10126,7,0),P270L10126S7O0.box),((270,10149,4,0),P270L10149S4O0.box),((270,10155,0,0),P270L10155S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L10088S18O0 : source (270,10088,18,0) = some P270L10088S18O0.box := by decide +kernel
theorem sourceP270L10088S19O0 : source (270,10088,19,0) = some P270L10088S19O0.box := by decide +kernel
theorem sourceP270L10088S21O0 : source (270,10088,21,0) = some P270L10088S21O0.box := by decide +kernel
theorem sourceP270L10088S32O0 : source (270,10088,32,0) = some P270L10088S32O0.box := by decide +kernel
theorem sourceP270L10089S4O0 : source (270,10089,4,0) = some P270L10089S4O0.box := by decide +kernel
theorem sourceP270L10089S5O0 : source (270,10089,5,0) = some P270L10089S5O0.box := by decide +kernel
theorem sourceP270L10099S0O0 : source (270,10099,0,0) = some P270L10099S0O0.box := by decide +kernel
theorem sourceP270L10100S0O0 : source (270,10100,0,0) = some P270L10100S0O0.box := by decide +kernel
theorem sourceP270L10100S1O0 : source (270,10100,1,0) = some P270L10100S1O0.box := by decide +kernel
theorem sourceP270L10125S0O0 : source (270,10125,0,0) = some P270L10125S0O0.box := by decide +kernel
theorem sourceP270L10126S4O0 : source (270,10126,4,0) = some P270L10126S4O0.box := by decide +kernel
theorem sourceP270L10126S5O0 : source (270,10126,5,0) = some P270L10126S5O0.box := by decide +kernel
theorem sourceP270L10126S6O0 : source (270,10126,6,0) = some P270L10126S6O0.box := by decide +kernel
theorem sourceP270L10126S7O0 : source (270,10126,7,0) = some P270L10126S7O0.box := by decide +kernel
theorem sourceP270L10149S4O0 : source (270,10149,4,0) = some P270L10149S4O0.box := by decide +kernel
theorem sourceP270L10155S0O0 : source (270,10155,0,0) = some P270L10155S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,10088,18,0) ∨ k = (270,10088,19,0) ∨ k = (270,10088,21,0) ∨ k = (270,10088,32,0) ∨ k = (270,10089,4,0) ∨ k = (270,10089,5,0) ∨ k = (270,10099,0,0) ∨ k = (270,10100,0,0) ∨ k = (270,10100,1,0) ∨ k = (270,10125,0,0) ∨ k = (270,10126,4,0) ∨ k = (270,10126,5,0) ∨ k = (270,10126,6,0) ∨ k = (270,10126,7,0) ∨ k = (270,10149,4,0) ∨ k = (270,10155,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L10088S18O0.box = b := Option.some.inj (sourceP270L10088S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10088S18O0 p w inside
  · subst k
    have same : P270L10088S19O0.box = b := Option.some.inj (sourceP270L10088S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10088S19O0 p w inside
  · subst k
    have same : P270L10088S21O0.box = b := Option.some.inj (sourceP270L10088S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10088S21O0 p w inside
  · subst k
    have same : P270L10088S32O0.box = b := Option.some.inj (sourceP270L10088S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10088S32O0 p w inside
  · subst k
    have same : P270L10089S4O0.box = b := Option.some.inj (sourceP270L10089S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10089S4O0 p w inside
  · subst k
    have same : P270L10089S5O0.box = b := Option.some.inj (sourceP270L10089S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10089S5O0 p w inside
  · subst k
    have same : P270L10099S0O0.box = b := Option.some.inj (sourceP270L10099S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10099S0O0 p w inside
  · subst k
    have same : P270L10100S0O0.box = b := Option.some.inj (sourceP270L10100S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10100S0O0 p w inside
  · subst k
    have same : P270L10100S1O0.box = b := Option.some.inj (sourceP270L10100S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10100S1O0 p w inside
  · subst k
    have same : P270L10125S0O0.box = b := Option.some.inj (sourceP270L10125S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10125S0O0 p w inside
  · subst k
    have same : P270L10126S4O0.box = b := Option.some.inj (sourceP270L10126S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10126S4O0 p w inside
  · subst k
    have same : P270L10126S5O0.box = b := Option.some.inj (sourceP270L10126S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10126S5O0 p w inside
  · subst k
    have same : P270L10126S6O0.box = b := Option.some.inj (sourceP270L10126S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10126S6O0 p w inside
  · subst k
    have same : P270L10126S7O0.box = b := Option.some.inj (sourceP270L10126S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10126S7O0 p w inside
  · subst k
    have same : P270L10149S4O0.box = b := Option.some.inj (sourceP270L10149S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10149S4O0 p w inside
  · subst k
    have same : P270L10155S0O0.box = b := Option.some.inj (sourceP270L10155S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0048.rowP270L10155S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0048
