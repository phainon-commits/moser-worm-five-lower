import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0004
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1146,6,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1505521650088580),(-2719696793371279,0),(0,2152720621883097)]),((515,1146,7,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1449653956279093),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1146,8,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1570525526246135),(-2719696793371279,0),(0,2152720621883097)]),((515,1146,9,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1606544955777874),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1146,10,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1505521650088580),(-2719696793371279,0),(0,2152720621883097)]),((515,1146,11,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1763435955276654),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1146,12,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1440517773931024),(-2719696793371279,0),(0,2152720621883097)]),((515,1151,0,0),[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-1961499943432767,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4419507289228328,-4079545190056918),(0,1076360310941548)]),((515,1151,2,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1840175131199227,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,1159,4,0),[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-972920914124163,0),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1162,2,0),[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1076360310941549,0),(-11558711371827934,-10878787173485114),(-1076360310941549,-17380291681948),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1170,1,0),[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-636397538448231),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1171,0,0),[(58951981266903670,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,4421398595017775),(-8839014578456656,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(-2152720621883098,-79084650608506),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1181,3,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-107215214744973),(-2719696793371279,0),(0,1076360310941548)]),((515,1181,6,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-9751554201152),(-2719696793371279,0),(0,1076360310941548)]),((515,1227,0,0),[(61310060517579817,66026219018932111),(337352712799856244,337794852659358022),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-2421810699618486,-2152720621883098),(-20397725950284588,-19037877553598949),(-4305441243766195,-2989925381092464),(-5439393586742557,-4079545190056918),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1146S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1146S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1146S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1146S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1146S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S10O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1146S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1146S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S12O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1151S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1151S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1151S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1151S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1151S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1151S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1159S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1159S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1159S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1162S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1162S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1162S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1170S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1170S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1170S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1171S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1171S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1171S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1181S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1181S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1181S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1181S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1181S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1181S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L1227S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1227S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1227S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0004
