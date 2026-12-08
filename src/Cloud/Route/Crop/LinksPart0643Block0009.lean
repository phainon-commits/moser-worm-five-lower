import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0009
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,4101,14,0),[(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-1808452495999970,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-1359848396685640,0),(0,2152720621883097)]),((643,4101,15,0),[(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-193167674641234),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((643,4101,17,0),[(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-30865870406146),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((643,4103,0,0),[(56593902016227524,58951981266903670),(331604894626333137,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-128599746927609),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,4103,1,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-568212319513901),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((643,4103,2,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-338211685104239),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((643,4103,5,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2271086749305439),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,4103,7,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-3258935114610500,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2866864701418551),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,4103,8,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-3616339339886742,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2565307993825464),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,4103,13,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-1509061119107724,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-155364819657057),(-2719696793371279,0),(0,2152720621883097)]),((643,4103,17,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-44861616896133),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,4118,1,0),[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-3199386718897555),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,4118,3,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1015947224100149),(-2719696793371279,0),(0,2152720621883097)]),((643,4118,5,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1774169654484544),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,4118,7,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1199619148999066),(-2719696793371279,0),(0,2152720621883097)]),((643,4118,9,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2047136070491202),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L4101S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4101S14O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4101S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L4101S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4101S15O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4101S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L4101S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4101S17O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4101S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L4103S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4103S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4103S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L4103S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4103S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4103S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L4103S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4103S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4103S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L4103S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4103S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4103S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L4103S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4103S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4103S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L4103S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4103S8O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4103S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L4103S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4103S13O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4103S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L4103S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4103S17O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4103S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L4118S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L4118S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L4118S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP643L4118S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP643L4118S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4118S9O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4118S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0009
