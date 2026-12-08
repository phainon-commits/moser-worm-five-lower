import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0015
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,4793,9,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,-73416600261483),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4840,1,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-3598849520661856,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1873461416189107),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((513,4840,2,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-3598849520661856,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1814685477884250),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((513,4840,3,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-653515540487881),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((513,4840,4,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-594739602183024),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((513,4852,5,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2173418445194551),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((513,4869,5,0),[(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-3105930901734125,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2505242224587328),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,4876,1,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2364928074596973),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4953,0,0),[(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(0,3537118876014220),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2578094613887495),(-3399620991714099,-2719696793371279),(-2152720621883098,0)]),((513,4959,0,0),[(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2154348402932413),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4971,1,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2239011752471336),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,5028,0,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-8285984884078537,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((513,5114,0,0),[(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,-52848480619297),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]),((513,5305,1,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,-221206725633273),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,5305,3,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-3193906738870972,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-2222335463483139),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,5305,4,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-670089507692545),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L4793S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4793S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4793S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L4840S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4840S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4840S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L4840S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4840S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4840S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L4840S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4840S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4840S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L4840S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4840S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4840S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L4852S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4852S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4852S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L4869S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4869S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4869S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L4876S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4876S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4876S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L4953S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4953S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4953S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L4959S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4959S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4959S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L4971S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4971S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4971S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L5028S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5028S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5028S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L5114S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5114S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5114S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L5305S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5305S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5305S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L5305S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5305S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5305S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L5305S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5305S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5305S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0015
