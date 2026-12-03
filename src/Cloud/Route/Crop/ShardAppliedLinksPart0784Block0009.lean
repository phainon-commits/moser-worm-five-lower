import Cloud.Route.Crop.AppliedLinksPart0784Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,4165,0,0),P784L4165S0O0.box),((784,4353,0,0),P784L4353S0O0.box),((784,4353,1,0),P784L4353S1O0.box),((784,4353,3,0),P784L4353S3O0.box),((784,4372,3,0),P784L4372S3O0.box),((784,4455,0,0),P784L4455S0O0.box),((784,4455,2,0),P784L4455S2O0.box),((784,4545,0,0),P784L4545S0O0.box),((784,4545,1,0),P784L4545S1O0.box),((784,4848,1,0),P784L4848S1O0.box),((784,4848,3,0),P784L4848S3O0.box),((784,4848,4,0),P784L4848S4O0.box),((784,5118,3,0),P784L5118S3O0.box),((784,5118,5,0),P784L5118S5O0.box),((784,5356,0,0),P784L5356S0O0.box),((784,5356,4,0),P784L5356S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L4165S0O0 : source (784,4165,0,0) = some P784L4165S0O0.box := by decide +kernel
theorem sourceP784L4353S0O0 : source (784,4353,0,0) = some P784L4353S0O0.box := by decide +kernel
theorem sourceP784L4353S1O0 : source (784,4353,1,0) = some P784L4353S1O0.box := by decide +kernel
theorem sourceP784L4353S3O0 : source (784,4353,3,0) = some P784L4353S3O0.box := by decide +kernel
theorem sourceP784L4372S3O0 : source (784,4372,3,0) = some P784L4372S3O0.box := by decide +kernel
theorem sourceP784L4455S0O0 : source (784,4455,0,0) = some P784L4455S0O0.box := by decide +kernel
theorem sourceP784L4455S2O0 : source (784,4455,2,0) = some P784L4455S2O0.box := by decide +kernel
theorem sourceP784L4545S0O0 : source (784,4545,0,0) = some P784L4545S0O0.box := by decide +kernel
theorem sourceP784L4545S1O0 : source (784,4545,1,0) = some P784L4545S1O0.box := by decide +kernel
theorem sourceP784L4848S1O0 : source (784,4848,1,0) = some P784L4848S1O0.box := by decide +kernel
theorem sourceP784L4848S3O0 : source (784,4848,3,0) = some P784L4848S3O0.box := by decide +kernel
theorem sourceP784L4848S4O0 : source (784,4848,4,0) = some P784L4848S4O0.box := by decide +kernel
theorem sourceP784L5118S3O0 : source (784,5118,3,0) = some P784L5118S3O0.box := by decide +kernel
theorem sourceP784L5118S5O0 : source (784,5118,5,0) = some P784L5118S5O0.box := by decide +kernel
theorem sourceP784L5356S0O0 : source (784,5356,0,0) = some P784L5356S0O0.box := by decide +kernel
theorem sourceP784L5356S4O0 : source (784,5356,4,0) = some P784L5356S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,4165,0,0) ∨ k = (784,4353,0,0) ∨ k = (784,4353,1,0) ∨ k = (784,4353,3,0) ∨ k = (784,4372,3,0) ∨ k = (784,4455,0,0) ∨ k = (784,4455,2,0) ∨ k = (784,4545,0,0) ∨ k = (784,4545,1,0) ∨ k = (784,4848,1,0) ∨ k = (784,4848,3,0) ∨ k = (784,4848,4,0) ∨ k = (784,5118,3,0) ∨ k = (784,5118,5,0) ∨ k = (784,5356,0,0) ∨ k = (784,5356,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L4165S0O0.box = b := Option.some.inj (sourceP784L4165S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4165S0O0 p w inside
  · subst k
    have same : P784L4353S0O0.box = b := Option.some.inj (sourceP784L4353S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4353S0O0 p w inside
  · subst k
    have same : P784L4353S1O0.box = b := Option.some.inj (sourceP784L4353S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4353S1O0 p w inside
  · subst k
    have same : P784L4353S3O0.box = b := Option.some.inj (sourceP784L4353S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4353S3O0 p w inside
  · subst k
    have same : P784L4372S3O0.box = b := Option.some.inj (sourceP784L4372S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4372S3O0 p w inside
  · subst k
    have same : P784L4455S0O0.box = b := Option.some.inj (sourceP784L4455S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4455S0O0 p w inside
  · subst k
    have same : P784L4455S2O0.box = b := Option.some.inj (sourceP784L4455S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4455S2O0 p w inside
  · subst k
    have same : P784L4545S0O0.box = b := Option.some.inj (sourceP784L4545S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4545S0O0 p w inside
  · subst k
    have same : P784L4545S1O0.box = b := Option.some.inj (sourceP784L4545S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4545S1O0 p w inside
  · subst k
    have same : P784L4848S1O0.box = b := Option.some.inj (sourceP784L4848S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4848S1O0 p w inside
  · subst k
    have same : P784L4848S3O0.box = b := Option.some.inj (sourceP784L4848S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4848S3O0 p w inside
  · subst k
    have same : P784L4848S4O0.box = b := Option.some.inj (sourceP784L4848S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L4848S4O0 p w inside
  · subst k
    have same : P784L5118S3O0.box = b := Option.some.inj (sourceP784L5118S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L5118S3O0 p w inside
  · subst k
    have same : P784L5118S5O0.box = b := Option.some.inj (sourceP784L5118S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L5118S5O0 p w inside
  · subst k
    have same : P784L5356S0O0.box = b := Option.some.inj (sourceP784L5356S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L5356S0O0 p w inside
  · subst k
    have same : P784L5356S4O0.box = b := Option.some.inj (sourceP784L5356S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0009.rowP784L5356S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0009
