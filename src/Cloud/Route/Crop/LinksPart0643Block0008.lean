import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0008
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,3806,0,0),[(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-2690900777353873,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2497632942656923),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((643,3806,1,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-11558711371827934,-10878787173485114),(-2690900777353873,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2633633004492228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((643,3806,2,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-2690900777353873,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2302517551248843),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((643,4045,0,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-6841055023664570,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),((643,4045,2,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-333883185430381),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),((643,4045,3,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-1047993397896637),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),((643,4045,4,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(-2719696793371279,0),(-4305441243766195,-177682497682484),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),((643,4045,5,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-2719696793371279,0),(-4305441243766195,-762279993504670),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),((643,4101,0,0),[(56593902016227524,61310060517579817),(332047034485834914,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-1076360310941549,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-239618882061844),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((643,4101,1,0),[(56593902016227524,61310060517579817),(331604894626333137,332047034485834914),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-1076360310941549,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-322282633366215),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((643,4101,3,0),[(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-1641002176670872,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-993479666279123),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((643,4101,4,0),[(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-569800468886497),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((643,4101,5,0),[(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-1696952736713501,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-727186504056318),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((643,4101,6,0),[(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-339582220542841),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L3806S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3806S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3806S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L3806S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3806S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3806S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L3806S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3806S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3806S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L3886S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3886S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3886S0O0.localLedger at h
  simp at h
theorem linksP643L3886S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3886S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3886S1O0.localLedger at h
  simp at h
theorem linksP643L4045S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4045S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4045S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L4045S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4045S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4045S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L4045S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4045S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4045S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L4045S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4045S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4045S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L4045S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4045S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4045S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L4101S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4101S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4101S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L4101S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4101S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4101S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L4101S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4101S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4101S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L4101S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4101S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4101S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L4101S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4101S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4101S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L4101S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4101S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4101S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0008
