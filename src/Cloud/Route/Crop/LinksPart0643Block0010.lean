import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0010
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,4118,11,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1484399407548242),(-2719696793371279,0),(0,2152720621883097)]),((643,4118,13,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-378859373901034),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,4118,17,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-378859373901034),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,4118,21,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-651825069331751),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,4118,23,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-82931084978251),(-2719696793371279,0),(0,2152720621883097)]),((643,4118,25,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1774169654484544),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,4118,26,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1199619148999066),(-2719696793371279,0),(0,2152720621883097)]),((643,4118,28,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2047136070491202),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,4118,29,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1484399407548242),(-2719696793371279,0),(0,2152720621883097)]),((643,4118,31,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1199619148999066),(-2719696793371279,0),(0,2152720621883097)]),((643,4118,32,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2047136070491202),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,4118,33,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1484399407548242),(-2719696793371279,0),(0,2152720621883097)]),((643,4118,37,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-82931084978251),(-2719696793371279,0),(0,2152720621883097)]),((643,4118,38,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-82931084978251),(-2719696793371279,0),(0,2152720621883097)]),((643,4123,0,0),[(59541501079572706,60131020892241743),(332489174345336692,336026293221350912),(225933468205408311,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2191775837851654),(-5439393586742557,-2719696793371279),(807270233206161,1076360310941548)]),((643,4124,0,0),[(59541501079572706,60131020892241743),(332489174345336692,336026293221350912),(225933468205408311,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3928148401959544,-2152720621883098),(-5439393586742557,-2719696793371279),(538180155470774,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L4118S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S11O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L4118S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S13O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L4118S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S17O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L4118S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S21O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L4118S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S23O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L4118S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S25O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L4118S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S26O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L4118S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S28O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L4118S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S29O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L4118S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S31O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L4118S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S32O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L4118S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S33O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L4118S37O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S37O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S37O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L4118S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S38O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S38O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP643L4123S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4123S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4123S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP643L4124S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4124S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4124S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0010
