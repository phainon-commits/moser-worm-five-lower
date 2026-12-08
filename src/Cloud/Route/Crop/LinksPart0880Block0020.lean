import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0020
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0020
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,12327,0,0),[(73100456770960552,73689976583629588),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-9418152720738551),(10878787173485113,12238635570170752),(-12864630333911714,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2313896165923372)]),((880,12327,1,0),[(73100456770960552,73689976583629588),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-9418152720738551),(10878787173485113,12238635570170752),(-12902195398835566,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2266459210616324)]),((880,12380,0,0),[(70742377520284405,75458536021636699),(349290489006404238,350174768725407793),(0,1768559438007110),(10878787173485113,12238635570170752),(-9682733434239044,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]),((880,12382,1,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10018829508382330,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,12382,2,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10018857610844005,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12382,3,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(13598483966856391,14958332363542030),(-10360161287308412,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,12382,4,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(13598483966856391,14958332363542030),(-10386994814752196,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12382,7,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10480276973113996,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,12382,8,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10480305075575670,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12382,11,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10267894420446607,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,12382,12,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10267923243484222,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12382,13,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10018854007964303,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12382,14,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10480276973113996,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,12382,15,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10480301472695968,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12407,3,0),[(70742377520284405,75458536021636699),(351943328163414903,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-10692727980495720,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((880,12455,0,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(15292476217318844,16318180760227669),(-10090877915077019,-9956332876209325),(13598483966856391,14278408165199210),(-10763603109415486,-10629058070547793),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L12327S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12327S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12327S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L12327S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12327S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12327S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L12380S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12380S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12380S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L12382S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L12382S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L12382S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L12382S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L12382S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L12382S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L12382S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L12382S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S12O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L12382S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S13O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L12382S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S14O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L12382S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12382S15O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12382S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L12407S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12407S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12407S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L12455S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12455S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12455S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0020
