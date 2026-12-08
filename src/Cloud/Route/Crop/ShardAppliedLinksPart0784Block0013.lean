import Cloud.Route.Crop.AppliedLinksPart0784Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,10590,6,0),P784L10590S6O0.box),((784,10709,6,0),P784L10709S6O0.box),((784,10711,5,0),P784L10711S5O0.box),((784,10711,6,0),P784L10711S6O0.box),((784,10714,0,0),P784L10714S0O0.box),((784,10726,3,0),P784L10726S3O0.box),((784,10772,0,0),P784L10772S0O0.box),((784,10772,1,0),P784L10772S1O0.box),((784,10774,4,0),P784L10774S4O0.box),((784,10791,0,0),P784L10791S0O0.box),((784,10791,1,0),P784L10791S1O0.box),((784,10791,5,0),P784L10791S5O0.box),((784,10791,6,0),P784L10791S6O0.box),((784,10792,8,0),P784L10792S8O0.box),((784,10792,10,0),P784L10792S10O0.box),((784,10792,11,0),P784L10792S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L10590S6O0 : source (784,10590,6,0) = some P784L10590S6O0.box := by decide +kernel
theorem sourceP784L10709S6O0 : source (784,10709,6,0) = some P784L10709S6O0.box := by decide +kernel
theorem sourceP784L10711S5O0 : source (784,10711,5,0) = some P784L10711S5O0.box := by decide +kernel
theorem sourceP784L10711S6O0 : source (784,10711,6,0) = some P784L10711S6O0.box := by decide +kernel
theorem sourceP784L10714S0O0 : source (784,10714,0,0) = some P784L10714S0O0.box := by decide +kernel
theorem sourceP784L10726S3O0 : source (784,10726,3,0) = some P784L10726S3O0.box := by decide +kernel
theorem sourceP784L10772S0O0 : source (784,10772,0,0) = some P784L10772S0O0.box := by decide +kernel
theorem sourceP784L10772S1O0 : source (784,10772,1,0) = some P784L10772S1O0.box := by decide +kernel
theorem sourceP784L10774S4O0 : source (784,10774,4,0) = some P784L10774S4O0.box := by decide +kernel
theorem sourceP784L10791S0O0 : source (784,10791,0,0) = some P784L10791S0O0.box := by decide +kernel
theorem sourceP784L10791S1O0 : source (784,10791,1,0) = some P784L10791S1O0.box := by decide +kernel
theorem sourceP784L10791S5O0 : source (784,10791,5,0) = some P784L10791S5O0.box := by decide +kernel
theorem sourceP784L10791S6O0 : source (784,10791,6,0) = some P784L10791S6O0.box := by decide +kernel
theorem sourceP784L10792S8O0 : source (784,10792,8,0) = some P784L10792S8O0.box := by decide +kernel
theorem sourceP784L10792S10O0 : source (784,10792,10,0) = some P784L10792S10O0.box := by decide +kernel
theorem sourceP784L10792S11O0 : source (784,10792,11,0) = some P784L10792S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,10590,6,0) ∨ k = (784,10709,6,0) ∨ k = (784,10711,5,0) ∨ k = (784,10711,6,0) ∨ k = (784,10714,0,0) ∨ k = (784,10726,3,0) ∨ k = (784,10772,0,0) ∨ k = (784,10772,1,0) ∨ k = (784,10774,4,0) ∨ k = (784,10791,0,0) ∨ k = (784,10791,1,0) ∨ k = (784,10791,5,0) ∨ k = (784,10791,6,0) ∨ k = (784,10792,8,0) ∨ k = (784,10792,10,0) ∨ k = (784,10792,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L10590S6O0.box = b := Option.some.inj (sourceP784L10590S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10590S6O0 p w inside
  · subst k
    have same : P784L10709S6O0.box = b := Option.some.inj (sourceP784L10709S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10709S6O0 p w inside
  · subst k
    have same : P784L10711S5O0.box = b := Option.some.inj (sourceP784L10711S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10711S5O0 p w inside
  · subst k
    have same : P784L10711S6O0.box = b := Option.some.inj (sourceP784L10711S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10711S6O0 p w inside
  · subst k
    have same : P784L10714S0O0.box = b := Option.some.inj (sourceP784L10714S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10714S0O0 p w inside
  · subst k
    have same : P784L10726S3O0.box = b := Option.some.inj (sourceP784L10726S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10726S3O0 p w inside
  · subst k
    have same : P784L10772S0O0.box = b := Option.some.inj (sourceP784L10772S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10772S0O0 p w inside
  · subst k
    have same : P784L10772S1O0.box = b := Option.some.inj (sourceP784L10772S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10772S1O0 p w inside
  · subst k
    have same : P784L10774S4O0.box = b := Option.some.inj (sourceP784L10774S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10774S4O0 p w inside
  · subst k
    have same : P784L10791S0O0.box = b := Option.some.inj (sourceP784L10791S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10791S0O0 p w inside
  · subst k
    have same : P784L10791S1O0.box = b := Option.some.inj (sourceP784L10791S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10791S1O0 p w inside
  · subst k
    have same : P784L10791S5O0.box = b := Option.some.inj (sourceP784L10791S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10791S5O0 p w inside
  · subst k
    have same : P784L10791S6O0.box = b := Option.some.inj (sourceP784L10791S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10791S6O0 p w inside
  · subst k
    have same : P784L10792S8O0.box = b := Option.some.inj (sourceP784L10792S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10792S8O0 p w inside
  · subst k
    have same : P784L10792S10O0.box = b := Option.some.inj (sourceP784L10792S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10792S10O0 p w inside
  · subst k
    have same : P784L10792S11O0.box = b := Option.some.inj (sourceP784L10792S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0013.rowP784L10792S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0013
