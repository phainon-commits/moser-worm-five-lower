import Cloud.Route.Crop.AppliedLinksPart0268Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((268,2197,0,0),P268L2197S0O0.box),((268,2197,1,0),P268L2197S1O0.box),((268,2200,0,0),P268L2200S0O0.box),((268,2200,1,0),P268L2200S1O0.box),((268,2200,2,0),P268L2200S2O0.box),((268,2248,0,0),P268L2248S0O0.box),((268,2248,1,0),P268L2248S1O0.box),((268,2248,2,0),P268L2248S2O0.box),((268,2248,3,0),P268L2248S3O0.box),((268,2248,4,0),P268L2248S4O0.box),((268,2265,0,0),P268L2265S0O0.box),((268,2265,1,0),P268L2265S1O0.box),((268,2265,2,0),P268L2265S2O0.box),((268,2265,3,0),P268L2265S3O0.box),((268,2265,4,0),P268L2265S4O0.box),((268,2265,5,0),P268L2265S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP268L2197S0O0 : source (268,2197,0,0) = some P268L2197S0O0.box := by decide +kernel
theorem sourceP268L2197S1O0 : source (268,2197,1,0) = some P268L2197S1O0.box := by decide +kernel
theorem sourceP268L2200S0O0 : source (268,2200,0,0) = some P268L2200S0O0.box := by decide +kernel
theorem sourceP268L2200S1O0 : source (268,2200,1,0) = some P268L2200S1O0.box := by decide +kernel
theorem sourceP268L2200S2O0 : source (268,2200,2,0) = some P268L2200S2O0.box := by decide +kernel
theorem sourceP268L2248S0O0 : source (268,2248,0,0) = some P268L2248S0O0.box := by decide +kernel
theorem sourceP268L2248S1O0 : source (268,2248,1,0) = some P268L2248S1O0.box := by decide +kernel
theorem sourceP268L2248S2O0 : source (268,2248,2,0) = some P268L2248S2O0.box := by decide +kernel
theorem sourceP268L2248S3O0 : source (268,2248,3,0) = some P268L2248S3O0.box := by decide +kernel
theorem sourceP268L2248S4O0 : source (268,2248,4,0) = some P268L2248S4O0.box := by decide +kernel
theorem sourceP268L2265S0O0 : source (268,2265,0,0) = some P268L2265S0O0.box := by decide +kernel
theorem sourceP268L2265S1O0 : source (268,2265,1,0) = some P268L2265S1O0.box := by decide +kernel
theorem sourceP268L2265S2O0 : source (268,2265,2,0) = some P268L2265S2O0.box := by decide +kernel
theorem sourceP268L2265S3O0 : source (268,2265,3,0) = some P268L2265S3O0.box := by decide +kernel
theorem sourceP268L2265S4O0 : source (268,2265,4,0) = some P268L2265S4O0.box := by decide +kernel
theorem sourceP268L2265S5O0 : source (268,2265,5,0) = some P268L2265S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (268,2197,0,0) ∨ k = (268,2197,1,0) ∨ k = (268,2200,0,0) ∨ k = (268,2200,1,0) ∨ k = (268,2200,2,0) ∨ k = (268,2248,0,0) ∨ k = (268,2248,1,0) ∨ k = (268,2248,2,0) ∨ k = (268,2248,3,0) ∨ k = (268,2248,4,0) ∨ k = (268,2265,0,0) ∨ k = (268,2265,1,0) ∨ k = (268,2265,2,0) ∨ k = (268,2265,3,0) ∨ k = (268,2265,4,0) ∨ k = (268,2265,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0268.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P268L2197S0O0.box = b := Option.some.inj (sourceP268L2197S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2197S0O0 p w inside
  · subst k
    have same : P268L2197S1O0.box = b := Option.some.inj (sourceP268L2197S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2197S1O0 p w inside
  · subst k
    have same : P268L2200S0O0.box = b := Option.some.inj (sourceP268L2200S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2200S0O0 p w inside
  · subst k
    have same : P268L2200S1O0.box = b := Option.some.inj (sourceP268L2200S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2200S1O0 p w inside
  · subst k
    have same : P268L2200S2O0.box = b := Option.some.inj (sourceP268L2200S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2200S2O0 p w inside
  · subst k
    have same : P268L2248S0O0.box = b := Option.some.inj (sourceP268L2248S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2248S0O0 p w inside
  · subst k
    have same : P268L2248S1O0.box = b := Option.some.inj (sourceP268L2248S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2248S1O0 p w inside
  · subst k
    have same : P268L2248S2O0.box = b := Option.some.inj (sourceP268L2248S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2248S2O0 p w inside
  · subst k
    have same : P268L2248S3O0.box = b := Option.some.inj (sourceP268L2248S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2248S3O0 p w inside
  · subst k
    have same : P268L2248S4O0.box = b := Option.some.inj (sourceP268L2248S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2248S4O0 p w inside
  · subst k
    have same : P268L2265S0O0.box = b := Option.some.inj (sourceP268L2265S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2265S0O0 p w inside
  · subst k
    have same : P268L2265S1O0.box = b := Option.some.inj (sourceP268L2265S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2265S1O0 p w inside
  · subst k
    have same : P268L2265S2O0.box = b := Option.some.inj (sourceP268L2265S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2265S2O0 p w inside
  · subst k
    have same : P268L2265S3O0.box = b := Option.some.inj (sourceP268L2265S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2265S3O0 p w inside
  · subst k
    have same : P268L2265S4O0.box = b := Option.some.inj (sourceP268L2265S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2265S4O0 p w inside
  · subst k
    have same : P268L2265S5O0.box = b := Option.some.inj (sourceP268L2265S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0004.rowP268L2265S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0004
