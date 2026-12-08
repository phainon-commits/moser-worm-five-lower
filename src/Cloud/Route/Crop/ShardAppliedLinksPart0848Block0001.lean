import Cloud.Route.Crop.AppliedLinksPart0848Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,402,1,0),P848L402S1O0.box),((848,492,5,0),P848L492S5O0.box),((848,492,6,0),P848L492S6O0.box),((848,495,1,0),P848L495S1O0.box),((848,523,2,0),P848L523S2O0.box),((848,524,5,0),P848L524S5O0.box),((848,524,6,0),P848L524S6O0.box),((848,558,3,0),P848L558S3O0.box),((848,562,3,0),P848L562S3O0.box),((848,576,4,0),P848L576S4O0.box),((848,576,5,0),P848L576S5O0.box),((848,577,0,0),P848L577S0O0.box),((848,578,2,0),P848L578S2O0.box),((848,592,0,0),P848L592S0O0.box),((848,594,1,0),P848L594S1O0.box),((848,596,0,0),P848L596S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L402S1O0 : source (848,402,1,0) = some P848L402S1O0.box := by decide +kernel
theorem sourceP848L492S5O0 : source (848,492,5,0) = some P848L492S5O0.box := by decide +kernel
theorem sourceP848L492S6O0 : source (848,492,6,0) = some P848L492S6O0.box := by decide +kernel
theorem sourceP848L495S1O0 : source (848,495,1,0) = some P848L495S1O0.box := by decide +kernel
theorem sourceP848L523S2O0 : source (848,523,2,0) = some P848L523S2O0.box := by decide +kernel
theorem sourceP848L524S5O0 : source (848,524,5,0) = some P848L524S5O0.box := by decide +kernel
theorem sourceP848L524S6O0 : source (848,524,6,0) = some P848L524S6O0.box := by decide +kernel
theorem sourceP848L558S3O0 : source (848,558,3,0) = some P848L558S3O0.box := by decide +kernel
theorem sourceP848L562S3O0 : source (848,562,3,0) = some P848L562S3O0.box := by decide +kernel
theorem sourceP848L576S4O0 : source (848,576,4,0) = some P848L576S4O0.box := by decide +kernel
theorem sourceP848L576S5O0 : source (848,576,5,0) = some P848L576S5O0.box := by decide +kernel
theorem sourceP848L577S0O0 : source (848,577,0,0) = some P848L577S0O0.box := by decide +kernel
theorem sourceP848L578S2O0 : source (848,578,2,0) = some P848L578S2O0.box := by decide +kernel
theorem sourceP848L592S0O0 : source (848,592,0,0) = some P848L592S0O0.box := by decide +kernel
theorem sourceP848L594S1O0 : source (848,594,1,0) = some P848L594S1O0.box := by decide +kernel
theorem sourceP848L596S0O0 : source (848,596,0,0) = some P848L596S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,402,1,0) ∨ k = (848,492,5,0) ∨ k = (848,492,6,0) ∨ k = (848,495,1,0) ∨ k = (848,523,2,0) ∨ k = (848,524,5,0) ∨ k = (848,524,6,0) ∨ k = (848,558,3,0) ∨ k = (848,562,3,0) ∨ k = (848,576,4,0) ∨ k = (848,576,5,0) ∨ k = (848,577,0,0) ∨ k = (848,578,2,0) ∨ k = (848,592,0,0) ∨ k = (848,594,1,0) ∨ k = (848,596,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L402S1O0.box = b := Option.some.inj (sourceP848L402S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L402S1O0 p w inside
  · subst k
    have same : P848L492S5O0.box = b := Option.some.inj (sourceP848L492S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L492S5O0 p w inside
  · subst k
    have same : P848L492S6O0.box = b := Option.some.inj (sourceP848L492S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L492S6O0 p w inside
  · subst k
    have same : P848L495S1O0.box = b := Option.some.inj (sourceP848L495S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L495S1O0 p w inside
  · subst k
    have same : P848L523S2O0.box = b := Option.some.inj (sourceP848L523S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L523S2O0 p w inside
  · subst k
    have same : P848L524S5O0.box = b := Option.some.inj (sourceP848L524S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L524S5O0 p w inside
  · subst k
    have same : P848L524S6O0.box = b := Option.some.inj (sourceP848L524S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L524S6O0 p w inside
  · subst k
    have same : P848L558S3O0.box = b := Option.some.inj (sourceP848L558S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L558S3O0 p w inside
  · subst k
    have same : P848L562S3O0.box = b := Option.some.inj (sourceP848L562S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L562S3O0 p w inside
  · subst k
    have same : P848L576S4O0.box = b := Option.some.inj (sourceP848L576S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L576S4O0 p w inside
  · subst k
    have same : P848L576S5O0.box = b := Option.some.inj (sourceP848L576S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L576S5O0 p w inside
  · subst k
    have same : P848L577S0O0.box = b := Option.some.inj (sourceP848L577S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L577S0O0 p w inside
  · subst k
    have same : P848L578S2O0.box = b := Option.some.inj (sourceP848L578S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L578S2O0 p w inside
  · subst k
    have same : P848L592S0O0.box = b := Option.some.inj (sourceP848L592S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L592S0O0 p w inside
  · subst k
    have same : P848L594S1O0.box = b := Option.some.inj (sourceP848L594S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L594S1O0 p w inside
  · subst k
    have same : P848L596S0O0.box = b := Option.some.inj (sourceP848L596S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0001.rowP848L596S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0001
