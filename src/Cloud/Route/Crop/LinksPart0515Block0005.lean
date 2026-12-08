import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0005
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1227,1,0),[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-2690900777353873,-2152720621883098),(-19037877553598949,-17678029156913310),(-4305441243766195,-2612933019452952),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1276,1,0),[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,1768559438007110),(-13598483966856393,-12238635570170754),(-4843621399236970,-4305441243766195),(-14958332363542032,-13598483966856393),(-6458161865649292,-4405813148805385),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,1299,0,0),[(56593902016227524,61310060517579817),(339121272237863355,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-4574531321501583,-4305441243766195),(-14958332363542032,-13598483966856393),(-6173839172822257,-4305441243766195),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,1299,2,0),[(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-4843621399236970,-4305441243766195),(-12238635570170754,-10878787173485114),(-6315288950494650,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]),((515,1299,4,0),[(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-4843621399236970,-4305441243766195),(-12238635570170754,-10878787173485114),(-6315248598241989,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]),((515,1353,0,0),[(56593902016227524,61310060517579817),(333815593923842024,334257733783343802),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-1076360310941549,-538180155470775),(-14958332363542032,-13598483966856393),(-2152720621883098,-107442916742133),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((515,1355,5,0),[(56593902016227524,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-538180155470775,0),(-12238635570170754,-10878787173485114),(-3631768311922143,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1369,4,0),[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-2152720621883098,-822029429904979),(-12238635570170754,-10878787173485114),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(0,2152720621883097)]),((515,1458,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-81830044941351),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1467,0,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3229080932824647,-2448971728827170),(-4079545190056918,-3399620991714099),(0,1076360310941548)]),((515,1488,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8099806796058981,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]),((515,1488,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-295776247399363),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1488,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-295776247399363),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1488,7,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-509722449857375),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1488,9,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-295776247399363),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1488,11,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-509722449857375),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1227S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1227S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1227S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1276S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1276S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1276S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1299S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1299S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1299S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1299S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1299S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1299S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1299S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1299S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1299S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1353S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1353S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1353S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1355S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1355S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1355S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1369S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1369S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1369S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1458S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1458S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1458S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1467S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1467S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1467S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1488S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1488S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1488S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1488S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1488S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L1488S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0005
