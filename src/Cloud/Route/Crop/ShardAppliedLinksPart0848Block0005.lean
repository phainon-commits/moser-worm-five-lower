import Cloud.Route.Crop.AppliedLinksPart0848Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,1294,3,0),P848L1294S3O0.box),((848,1301,0,0),P848L1301S0O0.box),((848,1305,13,0),P848L1305S13O0.box),((848,1309,1,0),P848L1309S1O0.box),((848,1309,2,0),P848L1309S2O0.box),((848,1310,2,0),P848L1310S2O0.box),((848,1310,3,0),P848L1310S3O0.box),((848,1319,1,0),P848L1319S1O0.box),((848,1342,5,0),P848L1342S5O0.box),((848,1345,0,0),P848L1345S0O0.box),((848,1345,2,0),P848L1345S2O0.box),((848,1381,0,0),P848L1381S0O0.box),((848,1443,4,0),P848L1443S4O0.box),((848,1446,4,0),P848L1446S4O0.box),((848,1461,2,0),P848L1461S2O0.box),((848,1461,5,0),P848L1461S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L1294S3O0 : source (848,1294,3,0) = some P848L1294S3O0.box := by decide +kernel
theorem sourceP848L1301S0O0 : source (848,1301,0,0) = some P848L1301S0O0.box := by decide +kernel
theorem sourceP848L1305S13O0 : source (848,1305,13,0) = some P848L1305S13O0.box := by decide +kernel
theorem sourceP848L1309S1O0 : source (848,1309,1,0) = some P848L1309S1O0.box := by decide +kernel
theorem sourceP848L1309S2O0 : source (848,1309,2,0) = some P848L1309S2O0.box := by decide +kernel
theorem sourceP848L1310S2O0 : source (848,1310,2,0) = some P848L1310S2O0.box := by decide +kernel
theorem sourceP848L1310S3O0 : source (848,1310,3,0) = some P848L1310S3O0.box := by decide +kernel
theorem sourceP848L1319S1O0 : source (848,1319,1,0) = some P848L1319S1O0.box := by decide +kernel
theorem sourceP848L1342S5O0 : source (848,1342,5,0) = some P848L1342S5O0.box := by decide +kernel
theorem sourceP848L1345S0O0 : source (848,1345,0,0) = some P848L1345S0O0.box := by decide +kernel
theorem sourceP848L1345S2O0 : source (848,1345,2,0) = some P848L1345S2O0.box := by decide +kernel
theorem sourceP848L1381S0O0 : source (848,1381,0,0) = some P848L1381S0O0.box := by decide +kernel
theorem sourceP848L1443S4O0 : source (848,1443,4,0) = some P848L1443S4O0.box := by decide +kernel
theorem sourceP848L1446S4O0 : source (848,1446,4,0) = some P848L1446S4O0.box := by decide +kernel
theorem sourceP848L1461S2O0 : source (848,1461,2,0) = some P848L1461S2O0.box := by decide +kernel
theorem sourceP848L1461S5O0 : source (848,1461,5,0) = some P848L1461S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,1294,3,0) ∨ k = (848,1301,0,0) ∨ k = (848,1305,13,0) ∨ k = (848,1309,1,0) ∨ k = (848,1309,2,0) ∨ k = (848,1310,2,0) ∨ k = (848,1310,3,0) ∨ k = (848,1319,1,0) ∨ k = (848,1342,5,0) ∨ k = (848,1345,0,0) ∨ k = (848,1345,2,0) ∨ k = (848,1381,0,0) ∨ k = (848,1443,4,0) ∨ k = (848,1446,4,0) ∨ k = (848,1461,2,0) ∨ k = (848,1461,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L1294S3O0.box = b := Option.some.inj (sourceP848L1294S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1294S3O0 p w inside
  · subst k
    have same : P848L1301S0O0.box = b := Option.some.inj (sourceP848L1301S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1301S0O0 p w inside
  · subst k
    have same : P848L1305S13O0.box = b := Option.some.inj (sourceP848L1305S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1305S13O0 p w inside
  · subst k
    have same : P848L1309S1O0.box = b := Option.some.inj (sourceP848L1309S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1309S1O0 p w inside
  · subst k
    have same : P848L1309S2O0.box = b := Option.some.inj (sourceP848L1309S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1309S2O0 p w inside
  · subst k
    have same : P848L1310S2O0.box = b := Option.some.inj (sourceP848L1310S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1310S2O0 p w inside
  · subst k
    have same : P848L1310S3O0.box = b := Option.some.inj (sourceP848L1310S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1310S3O0 p w inside
  · subst k
    have same : P848L1319S1O0.box = b := Option.some.inj (sourceP848L1319S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1319S1O0 p w inside
  · subst k
    have same : P848L1342S5O0.box = b := Option.some.inj (sourceP848L1342S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1342S5O0 p w inside
  · subst k
    have same : P848L1345S0O0.box = b := Option.some.inj (sourceP848L1345S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1345S0O0 p w inside
  · subst k
    have same : P848L1345S2O0.box = b := Option.some.inj (sourceP848L1345S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1345S2O0 p w inside
  · subst k
    have same : P848L1381S0O0.box = b := Option.some.inj (sourceP848L1381S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1381S0O0 p w inside
  · subst k
    have same : P848L1443S4O0.box = b := Option.some.inj (sourceP848L1443S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1443S4O0 p w inside
  · subst k
    have same : P848L1446S4O0.box = b := Option.some.inj (sourceP848L1446S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1446S4O0 p w inside
  · subst k
    have same : P848L1461S2O0.box = b := Option.some.inj (sourceP848L1461S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1461S2O0 p w inside
  · subst k
    have same : P848L1461S5O0.box = b := Option.some.inj (sourceP848L1461S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0005.rowP848L1461S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0005
