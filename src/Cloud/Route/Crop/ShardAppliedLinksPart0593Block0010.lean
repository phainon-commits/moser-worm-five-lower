import Cloud.Route.Crop.AppliedLinksPart0593Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,2381,1,0),P593L2381S1O0.box),((593,2402,0,0),P593L2402S0O0.box),((593,2402,1,0),P593L2402S1O0.box),((593,2420,0,0),P593L2420S0O0.box),((593,2420,2,0),P593L2420S2O0.box),((593,2422,1,0),P593L2422S1O0.box),((593,2422,2,0),P593L2422S2O0.box),((593,2432,0,0),P593L2432S0O0.box),((593,2451,0,0),P593L2451S0O0.box),((593,2451,1,0),P593L2451S1O0.box),((593,2451,2,0),P593L2451S2O0.box),((593,2459,0,0),P593L2459S0O0.box),((593,2459,1,0),P593L2459S1O0.box),((593,2459,3,0),P593L2459S3O0.box),((593,2467,0,0),P593L2467S0O0.box),((593,2467,1,0),P593L2467S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L2381S1O0 : source (593,2381,1,0) = some P593L2381S1O0.box := by decide +kernel
theorem sourceP593L2402S0O0 : source (593,2402,0,0) = some P593L2402S0O0.box := by decide +kernel
theorem sourceP593L2402S1O0 : source (593,2402,1,0) = some P593L2402S1O0.box := by decide +kernel
theorem sourceP593L2420S0O0 : source (593,2420,0,0) = some P593L2420S0O0.box := by decide +kernel
theorem sourceP593L2420S2O0 : source (593,2420,2,0) = some P593L2420S2O0.box := by decide +kernel
theorem sourceP593L2422S1O0 : source (593,2422,1,0) = some P593L2422S1O0.box := by decide +kernel
theorem sourceP593L2422S2O0 : source (593,2422,2,0) = some P593L2422S2O0.box := by decide +kernel
theorem sourceP593L2432S0O0 : source (593,2432,0,0) = some P593L2432S0O0.box := by decide +kernel
theorem sourceP593L2451S0O0 : source (593,2451,0,0) = some P593L2451S0O0.box := by decide +kernel
theorem sourceP593L2451S1O0 : source (593,2451,1,0) = some P593L2451S1O0.box := by decide +kernel
theorem sourceP593L2451S2O0 : source (593,2451,2,0) = some P593L2451S2O0.box := by decide +kernel
theorem sourceP593L2459S0O0 : source (593,2459,0,0) = some P593L2459S0O0.box := by decide +kernel
theorem sourceP593L2459S1O0 : source (593,2459,1,0) = some P593L2459S1O0.box := by decide +kernel
theorem sourceP593L2459S3O0 : source (593,2459,3,0) = some P593L2459S3O0.box := by decide +kernel
theorem sourceP593L2467S0O0 : source (593,2467,0,0) = some P593L2467S0O0.box := by decide +kernel
theorem sourceP593L2467S1O0 : source (593,2467,1,0) = some P593L2467S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,2381,1,0) ∨ k = (593,2402,0,0) ∨ k = (593,2402,1,0) ∨ k = (593,2420,0,0) ∨ k = (593,2420,2,0) ∨ k = (593,2422,1,0) ∨ k = (593,2422,2,0) ∨ k = (593,2432,0,0) ∨ k = (593,2451,0,0) ∨ k = (593,2451,1,0) ∨ k = (593,2451,2,0) ∨ k = (593,2459,0,0) ∨ k = (593,2459,1,0) ∨ k = (593,2459,3,0) ∨ k = (593,2467,0,0) ∨ k = (593,2467,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P593L2381S1O0.box = b := Option.some.inj (sourceP593L2381S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2381S1O0 p w inside
  · subst k
    have same : P593L2402S0O0.box = b := Option.some.inj (sourceP593L2402S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2402S0O0 p w inside
  · subst k
    have same : P593L2402S1O0.box = b := Option.some.inj (sourceP593L2402S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2402S1O0 p w inside
  · subst k
    have same : P593L2420S0O0.box = b := Option.some.inj (sourceP593L2420S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2420S0O0 p w inside
  · subst k
    have same : P593L2420S2O0.box = b := Option.some.inj (sourceP593L2420S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2420S2O0 p w inside
  · subst k
    have same : P593L2422S1O0.box = b := Option.some.inj (sourceP593L2422S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2422S1O0 p w inside
  · subst k
    have same : P593L2422S2O0.box = b := Option.some.inj (sourceP593L2422S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2422S2O0 p w inside
  · subst k
    have same : P593L2432S0O0.box = b := Option.some.inj (sourceP593L2432S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2432S0O0 p w inside
  · subst k
    have same : P593L2451S0O0.box = b := Option.some.inj (sourceP593L2451S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2451S0O0 p w inside
  · subst k
    have same : P593L2451S1O0.box = b := Option.some.inj (sourceP593L2451S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2451S1O0 p w inside
  · subst k
    have same : P593L2451S2O0.box = b := Option.some.inj (sourceP593L2451S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2451S2O0 p w inside
  · subst k
    have same : P593L2459S0O0.box = b := Option.some.inj (sourceP593L2459S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2459S0O0 p w inside
  · subst k
    have same : P593L2459S1O0.box = b := Option.some.inj (sourceP593L2459S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2459S1O0 p w inside
  · subst k
    have same : P593L2459S3O0.box = b := Option.some.inj (sourceP593L2459S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2459S3O0 p w inside
  · subst k
    have same : P593L2467S0O0.box = b := Option.some.inj (sourceP593L2467S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2467S0O0 p w inside
  · subst k
    have same : P593L2467S1O0.box = b := Option.some.inj (sourceP593L2467S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0010.rowP593L2467S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0010
