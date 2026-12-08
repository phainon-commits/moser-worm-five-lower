import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0038
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0038
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,22074,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7823306675640704,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-5998672926323576),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098)]),((880,22074,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8575471224094330,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4742769590621484),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098)]),((880,22074,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8606942378290395,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4727746302840516),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098)]),((880,22074,4,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7566874595161989,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6233659225664722),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098)]),((880,22074,5,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7120670914449047,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6557697182021702),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098)]),((880,22110,0,0),[(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,12379916066049770),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(16318180760227669,17678029156913308),(-8610882487532389,-6796966584752463),(9518938776799473,9858900875970883),(-2152720621883098,-1076360310941549)]),((880,22270,0,0),[(63668139768255964,66026219018932111),(367860363105478894,382008838609535774),(14148475504056880,15917034942063990),(0,5439393586742556),(-12063506253189018,-8610882487532389),(0,5439393586742556),(-17221764975064777,-9011387242106476),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((880,22373,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4907287165873239),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,22373,5,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-5209363408719338),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,22382,1,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-5609533816057090),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((880,22382,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-5100577338424338),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((880,22382,3,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6554809113652662),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((880,22434,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,15917034942063990),(0,5439393586742556),(-11860135223232012,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,22434,1,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-12798768251809167,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]),((880,22439,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(0,2719696793371278),(-11625683591238627,-8610882487532389),(0,5439393586742556),(-12777442086277702,-8610882487532389),(5439393586742556,6119317785085375),(-2152720621883098,0)]),((880,22439,1,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(0,2719696793371278),(-11638375815852468,-8610882487532389),(0,5439393586742556),(-12776653776198927,-8610882487532389),(5439393586742556,6119317785085375),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L22074S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22074S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22074S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L22074S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22074S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22074S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L22074S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22074S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22074S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L22074S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22074S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22074S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L22074S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22074S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22074S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L22110S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22110S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22110S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L22270S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22270S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22270S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L22373S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22373S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22373S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L22373S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22373S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22373S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L22382S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22382S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22382S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L22382S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22382S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22382S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L22382S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22382S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22382S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L22434S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22434S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22434S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L22434S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22434S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22434S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L22439S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22439S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22439S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L22439S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22439S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22439S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0038
