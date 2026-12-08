import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0006
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,10293,2,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(11558711371827932,11898673470999342),(-10225422953944712,-9687242798473938),(4079545190056917,4759469388399736),(-11469828779942112,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2688014870712652)]),((880,10293,5,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(11558711371827932,11884775317513281),(-10070863738188999,-9935323403803655),(4456700221714970,4759469388399736),(-11422665643492407,-11227535119989578),(4079545190056917,4454183249955226),(-3229080932824647,-2904537132157520)]),((880,10296,2,0),[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(-10303686868557126,-9687242798473938),(4079545190056917,4759469388399736),(-12502539482719245,-11839963420357035),(1359848396685639,2719696793371278),(-3229080932824647,-2719333983385297)]),((880,10296,8,0),[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2297217715207353)]),((880,10322,0,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,12578597669342161),(-11111173634833372,-10763603109415486),(5269412537156851,5439393586742556),(-12399209613444797,-11839963420357035),(1770487511429206,2719696793371278),(-3986021458611106,-3229080932824647)]),((880,10322,2,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-11301783264886261,-10763603109415486),(4759469388399736,5439393586742556),(-12537984613226502,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,10322,4,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-11301783264886261,-10763603109415486),(4759469388399736,5439393586742556),(-12538001186473131,-11839963420357035),(4079545190056917,5060168880839750),(-3891064681763865,-2152720621883098)]),((880,10331,0,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(12238635570170752,12408616619756456),(-10225422953944712,-9810298434116267),(5269412537156851,5439393586742556),(-11296229786113757,-10763603109415486),(2719696793371278,3431466935471153),(-3229080932824647,-2643739082056047)]),((880,10333,6,0),[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(5099431487571146,5439393586742556),(-11722048373473369,-10807720371365206),(4079545190056917,5386882335663358),(-3229080932824647,-2478040482838011)]),((880,10525,3,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-72094343410887)]),((880,10525,4,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-72008594873982)]),((880,10525,10,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-71923566913017)]),((880,10525,21,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-227168770963971)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L10293S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10293S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10293S1O0.localLedger at h
  simp at h
theorem linksP880L10293S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10293S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10293S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L10293S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10293S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10293S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L10296S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10296S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10296S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L10296S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10296S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10296S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L10322S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10322S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10322S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L10322S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10322S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10322S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L10322S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10322S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10322S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L10331S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10331S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10331S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L10333S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10333S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10333S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L10495S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10495S20O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10495S20O0.localLedger at h
  simp at h
theorem linksP880L10495S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10495S21O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10495S21O0.localLedger at h
  simp at h
theorem linksP880L10525S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10525S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10525S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L10525S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10525S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10525S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L10525S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10525S10O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10525S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L10525S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10525S21O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10525S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0006
