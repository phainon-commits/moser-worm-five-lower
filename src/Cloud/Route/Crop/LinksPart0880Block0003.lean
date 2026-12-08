import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0003
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,5745,1,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-12398525786877377,-11839963420357035),(8159090380113834,10669580919562917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]),((880,5759,0,0),[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-12343834073002590,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195)]),((880,5759,1,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-12397951487852895,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]),((880,5820,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10478631177666169,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]),((880,6366,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-12656698058252108,-11839963420357035),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]),((880,6416,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12753598228410552,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,6416,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12753598228410552,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,6416,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12753598228410552,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,6416,4,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12753598228410552,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,6422,0,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,11495636347046215),(12238635570170752,13598483966856391),(-11301783264886261,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-6315961968422964,-4305441243766195)]),((880,6438,2,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(-10604816274617568,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744)]),((880,6906,0,0),[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-12607289607172181,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]),((880,6906,30,0),[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9618710261936345,-8610882487532389),(8159090380113834,9518938776799473),(-10763603109415486,-9595586980009573),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((880,6906,32,0),[(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-10763603109415486,-8860866854496589),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((880,6907,10,0),[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-10763603109415486,-8826832611680594),(0,1359848396685639),(-3229080932824647,-2152720621883098)]),((880,6907,11,0),[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-10763603109415486,-8643368933228447),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L5745S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L5745S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L5745S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L5759S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L5759S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L5759S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L5759S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L5759S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L5759S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L5820S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L5820S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L5820S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L6366S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6366S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6366S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L6416S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6416S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6416S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L6416S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6416S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6416S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L6416S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6416S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6416S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L6416S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6416S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6416S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L6422S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6422S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6422S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L6438S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6438S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6438S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L6906S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6906S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6906S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L6906S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6906S30O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6906S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L6906S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6906S32O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6906S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L6907S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6907S10O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6907S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L6907S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6907S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6907S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0003
