import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0019
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,11923,22,0),[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-637504343092654)]),((784,11988,26,0),[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-167510847708090)]),((784,12109,7,0),[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,679924198342819),(-2152720621883098,-148264264340559)]),((784,12125,2,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,-398332938689784)]),((784,12725,0,0),[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,15917034942063990),(-13598483966856393,-10878787173485114),(-15912631253494987,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]),((784,12725,1,0),[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-14683752397860879,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-5244351694080),(0,5439393586742556),(-8610882487532389,0)]),((784,12725,2,0),[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-8610882487532389,-2229765322004390),(-21757574346970227,-16318180760227671),(-15410542585149990,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]),((784,12725,3,0),[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-8610882487532389,-2222286464319193),(-16318180760227671,-10878787173485114),(-16128195869515091,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]),((784,12725,6,0),[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-17055409931165055,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-735078251755352),(0,5439393586742556),(-8610882487532389,0)]),((784,12725,7,0),[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-16947942514840949,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-73093061664252),(0,5439393586742556),(-8610882487532389,0)]),((784,12725,8,0),[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-14683752397860879,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-668344993340887),(0,5439393586742556),(-8610882487532389,0)]),((784,12725,9,0),[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-14683752397860879,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1524708425653059),(0,5439393586742556),(-8610882487532389,0)]),((784,12729,0,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-15688001792144912,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-1619291944163183)]),((784,12729,1,0),[(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]),((784,12729,2,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-792327289642546),(-21757574346970227,-16318180760227671),(-16553880429749792,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]),((784,12729,3,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-783335222482553),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L11923S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11923S22O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11923S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L11988S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11988S26O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11988S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L12109S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12109S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12109S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L12125S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12125S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12125S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L12725S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12725S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12725S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L12725S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12725S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12725S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L12725S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12725S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12725S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L12725S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12725S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12725S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L12725S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12725S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12725S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L12725S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12725S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12725S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L12725S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12725S8O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12725S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L12725S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12725S9O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12725S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L12729S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12729S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12729S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L12729S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12729S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12729S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L12729S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12729S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12729S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L12729S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12729S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12729S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0019
