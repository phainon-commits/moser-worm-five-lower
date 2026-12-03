import Cloud.Route.Crop.AppliedLinksPart0272Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0272Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((272,282,0,0),P272L282S0O0.box),((272,282,1,0),P272L282S1O0.box),((272,282,2,0),P272L282S2O0.box),((272,295,0,0),P272L295S0O0.box),((272,295,1,0),P272L295S1O0.box),((272,295,2,0),P272L295S2O0.box),((272,295,6,0),P272L295S6O0.box),((272,295,7,0),P272L295S7O0.box),((272,301,0,0),P272L301S0O0.box),((272,301,1,0),P272L301S1O0.box),((272,301,2,0),P272L301S2O0.box),((272,301,3,0),P272L301S3O0.box),((272,316,0,0),P272L316S0O0.box),((272,316,4,0),P272L316S4O0.box),((272,316,9,0),P272L316S9O0.box),((272,322,0,0),P272L322S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP272L282S0O0 : source (272,282,0,0) = some P272L282S0O0.box := by decide +kernel
theorem sourceP272L282S1O0 : source (272,282,1,0) = some P272L282S1O0.box := by decide +kernel
theorem sourceP272L282S2O0 : source (272,282,2,0) = some P272L282S2O0.box := by decide +kernel
theorem sourceP272L295S0O0 : source (272,295,0,0) = some P272L295S0O0.box := by decide +kernel
theorem sourceP272L295S1O0 : source (272,295,1,0) = some P272L295S1O0.box := by decide +kernel
theorem sourceP272L295S2O0 : source (272,295,2,0) = some P272L295S2O0.box := by decide +kernel
theorem sourceP272L295S6O0 : source (272,295,6,0) = some P272L295S6O0.box := by decide +kernel
theorem sourceP272L295S7O0 : source (272,295,7,0) = some P272L295S7O0.box := by decide +kernel
theorem sourceP272L301S0O0 : source (272,301,0,0) = some P272L301S0O0.box := by decide +kernel
theorem sourceP272L301S1O0 : source (272,301,1,0) = some P272L301S1O0.box := by decide +kernel
theorem sourceP272L301S2O0 : source (272,301,2,0) = some P272L301S2O0.box := by decide +kernel
theorem sourceP272L301S3O0 : source (272,301,3,0) = some P272L301S3O0.box := by decide +kernel
theorem sourceP272L316S0O0 : source (272,316,0,0) = some P272L316S0O0.box := by decide +kernel
theorem sourceP272L316S4O0 : source (272,316,4,0) = some P272L316S4O0.box := by decide +kernel
theorem sourceP272L316S9O0 : source (272,316,9,0) = some P272L316S9O0.box := by decide +kernel
theorem sourceP272L322S0O0 : source (272,322,0,0) = some P272L322S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (272,282,0,0) ∨ k = (272,282,1,0) ∨ k = (272,282,2,0) ∨ k = (272,295,0,0) ∨ k = (272,295,1,0) ∨ k = (272,295,2,0) ∨ k = (272,295,6,0) ∨ k = (272,295,7,0) ∨ k = (272,301,0,0) ∨ k = (272,301,1,0) ∨ k = (272,301,2,0) ∨ k = (272,301,3,0) ∨ k = (272,316,0,0) ∨ k = (272,316,4,0) ∨ k = (272,316,9,0) ∨ k = (272,322,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0272.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P272L282S0O0.box = b := Option.some.inj (sourceP272L282S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L282S0O0 p w inside
  · subst k
    have same : P272L282S1O0.box = b := Option.some.inj (sourceP272L282S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L282S1O0 p w inside
  · subst k
    have same : P272L282S2O0.box = b := Option.some.inj (sourceP272L282S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L282S2O0 p w inside
  · subst k
    have same : P272L295S0O0.box = b := Option.some.inj (sourceP272L295S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L295S0O0 p w inside
  · subst k
    have same : P272L295S1O0.box = b := Option.some.inj (sourceP272L295S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L295S1O0 p w inside
  · subst k
    have same : P272L295S2O0.box = b := Option.some.inj (sourceP272L295S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L295S2O0 p w inside
  · subst k
    have same : P272L295S6O0.box = b := Option.some.inj (sourceP272L295S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L295S6O0 p w inside
  · subst k
    have same : P272L295S7O0.box = b := Option.some.inj (sourceP272L295S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L295S7O0 p w inside
  · subst k
    have same : P272L301S0O0.box = b := Option.some.inj (sourceP272L301S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L301S0O0 p w inside
  · subst k
    have same : P272L301S1O0.box = b := Option.some.inj (sourceP272L301S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L301S1O0 p w inside
  · subst k
    have same : P272L301S2O0.box = b := Option.some.inj (sourceP272L301S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L301S2O0 p w inside
  · subst k
    have same : P272L301S3O0.box = b := Option.some.inj (sourceP272L301S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L301S3O0 p w inside
  · subst k
    have same : P272L316S0O0.box = b := Option.some.inj (sourceP272L316S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L316S0O0 p w inside
  · subst k
    have same : P272L316S4O0.box = b := Option.some.inj (sourceP272L316S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L316S4O0 p w inside
  · subst k
    have same : P272L316S9O0.box = b := Option.some.inj (sourceP272L316S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L316S9O0 p w inside
  · subst k
    have same : P272L322S0O0.box = b := Option.some.inj (sourceP272L322S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0000.rowP272L322S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0272Block0000
