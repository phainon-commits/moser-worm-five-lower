import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0004
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,1076,6,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2168491146914237)]),((848,1079,3,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1097174867555344)]),((848,1081,1,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1143672191836138)]),((848,1083,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(2719696793371278,3394461037477035),(-9441570357936966,-9149062643003164),(-2039772595028460,-1359848396685640),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-2152720621883098,-1791696943658330)]),((848,1083,4,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-2152720621883098,-1167359684724226)]),((848,1107,1,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-481119908479960)]),((848,1107,2,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-444168774257310)]),((848,1181,1,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(2719696793371278,4079545190056917),(-9405223066352355,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2623975845739266),(-2152720621883098,-1243074201659579)]),((848,1200,0,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-10225422953944712,-9687242798473938),(-849905247928525,-679924198342820),(-12553384041648348,-11839963420357035),(0,1359848396685639),(-3229080932824647,-2777579577798035)]),((848,1201,0,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-10171235643228190,-9687242798473938),(-1359848396685640,-679924198342820),(-12109053498092422,-11839963420357035),(0,1359848396685639),(-3229080932824647,-2737836932382356)]),((848,1205,2,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12916323731298583,-11839963420357035),(2719696793371278,4998060278810639),(-4305441243766195,-2152720621883098)]),((848,1205,4,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-3152418858527694)]),((848,1208,2,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2303826837732512)]),((848,1247,0,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(4759469388399736,4929450437985441),(-9687242798473938,-9149062643003164),(-509943148757115,-339962099171410),(-11301783264886261,-10763603109415486),(0,679924198342819),(-3229080932824647,-2430852126230393)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L1076S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1076S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1076S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L1079S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1079S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1079S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L1081S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1081S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1081S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L1083S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1083S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1083S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L1083S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1083S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1083S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L1107S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1107S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1107S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L1107S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1107S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1107S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L1181S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1181S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1181S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L1200S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1200S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1200S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L1201S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1201S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1201S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L1205S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1205S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1205S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L1205S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1205S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1205S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L1208S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1208S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1208S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L1247S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1247S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1247S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L1271S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1271S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1271S1O0.localLedger at h
  simp at h
theorem linksP848L1276S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1276S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1276S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0004
