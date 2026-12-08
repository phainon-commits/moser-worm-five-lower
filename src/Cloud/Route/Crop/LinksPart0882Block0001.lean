import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0882Block0001
import Cloud.Route.Crop.Target0882
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0882Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((882,1369,1,0),[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,12379916066049770),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4334840742133668),(2719696793371278,4079545190056917),(0,538180155470774)]),((882,1679,2,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8551883891261955,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(0,1076360310941548)]),((882,1870,1,0),[(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-6505076403399565),(4079545190056917,5439393586742556),(0,1076360310941548)]),((882,2052,0,0),[(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4807366341372725),(2719696793371278,4079545190056917),(0,269090077735387)]),((882,2065,0,0),[(72510936958291515,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-6458161865649292,-5193254212996219),(4079545190056917,5439393586742556),(0,269090077735387)]),((882,2210,2,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8565832079739876,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]),((882,2292,0,0),[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-7957923231670480,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6684493327370542),(2719696793371278,4079545190056917),(0,269090077735387)]),((882,2298,0,0),[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-7903368427224365,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6765277816622403),(4079545190056917,5439393586742556),(0,269090077735387)]),((882,2305,0,0),[(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8431974290175319,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,269090077735387)]),((882,2305,1,0),[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8552697421498643,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,269090077735387)]),((882,2311,0,0),[(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8470031508466451,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,269090077735387)]),((882,2311,1,0),[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8590546393343005,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,269090077735387)]),((882,2350,0,0),[(73100456770960552,75458536021636699),(353711887601422013,354596167320425568),(10611356628042660,14148475504056880),(19037877553598947,19717801751941766),(-7534522176590841,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6601702034124724),(4079545190056917,5439393586742556),(0,1076360310941548)]),((882,2636,0,0),[(71921417145622478,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-4036351166030808),(10878787173485113,13598483966856391),(-6458161865649292,-5451090695982733),(2719696793371278,5439393586742556),(0,2152720621883097)]),((882,2722,7,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-5666497505871895,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,-1635747736913625),(5439393586742556,8159090380113834),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0882.rows batchQueries = true := by native_decide
theorem linksP882L1369S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L1369S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L1369S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP882L1679S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L1679S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L1679S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP882L1870S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L1870S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L1870S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP882L2052S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2052S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2052S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP882L2065S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2065S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2065S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP882L2210S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2210S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2210S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP882L2292S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2292S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2292S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP882L2298S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2298S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2298S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP882L2305S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2305S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2305S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP882L2305S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2305S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2305S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP882L2311S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2311S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2311S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP882L2311S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2311S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2311S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP882L2350S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2350S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2350S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP882L2636S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2636S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2636S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP882L2722S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2722S3O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2722S3O0.localLedger at h
  simp at h
theorem linksP882L2722S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2722S7O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2722S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0882Block0001
