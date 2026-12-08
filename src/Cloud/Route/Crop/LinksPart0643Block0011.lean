import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0011
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,4131,0,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(225491328345906533,226375608064910089),(-10878787173485114,-9518938776799475),(-3594715576491900,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2490372419481662),(-2719696793371279,-2039772595028460),(807270233206161,1076360310941548)]),((643,4138,2,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-1906227445350034,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1046454247687987),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]),((643,4138,3,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-386216454252307),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]),((643,4138,8,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,-63286023115690),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]),((643,4140,0,0),[(59541501079572706,60131020892241743),(328952055469322472,332489174345336692),(224607048626902978,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,-171925095918853),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-2549715743785575),(1076360310941548,2152720621883097)]),((643,4140,2,0),[(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(224607048626902978,226375608064910089),(-9518938776799475,-8159090380113836),(-1551477821838150,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1036368346250498),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]),((643,4140,3,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(224607048626902978,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-375469784677490),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]),((643,4140,4,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(224607048626902978,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-375470505253431),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]),((643,4146,0,0),[(60720540704910780,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2567879729356678),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]),((643,4146,1,0),[(60720540704910780,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2567879729356678),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]),((643,4146,3,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-1472956661615020,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-186294821321897),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((643,4146,4,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-2132998458394917,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((643,4146,5,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-1611603398879337,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((643,4163,0,0),[(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(-2059053675969135,0),(-10878787173485114,-9518938776799475),(-2152720621883098,-1614540466412324),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,4170,0,0),[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-310697933972737),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]),((643,4170,1,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1738449263968062),(-2719696793371279,0),(2152720621883097,3229080932824645)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L4131S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4131S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4131S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L4138S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4138S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4138S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L4138S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4138S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4138S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L4138S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4138S8O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4138S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L4140S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4140S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4140S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L4140S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4140S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4140S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L4140S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4140S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4140S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L4140S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4140S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4140S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L4146S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4146S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4146S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L4146S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4146S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4146S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L4146S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4146S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4146S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L4146S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4146S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4146S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L4146S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4146S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4146S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L4163S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4163S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4163S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP643L4170S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP643L4170S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0011
