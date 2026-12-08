import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0010
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,3161,8,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-235735698319140)]),((848,3177,0,0),[(71921417145622478,72510936958291515),(344869090411386463,345753370130390018),(7074237752028440,8842797190035550),(2719696793371278,3059658892542687),(-8072702332061615,-7534522176590841),(-1699810495857050,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1151241842089822)]),((848,3177,1,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1140812946504713)]),((848,3216,4,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-6591088671098878),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]),((848,3266,4,0),[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-8082731307999812),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1093804733882190)]),((848,3267,6,0),[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(3399620991714097,4079545190056917),(-8610882487532389,-8102789259876210),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1080105864679640)]),((848,3316,6,0),[(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-33874995533170)]),((848,3348,0,0),[(73100456770960552,73689976583629588),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-8610882487532389,-8341792409797002),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1218771336918407)]),((848,3368,3,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-6490366566152662),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]),((848,3545,1,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-68665122510622)]),((848,3559,3,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-179030695266933)]),((848,3573,0,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-8610882487532389,-8341792409797002),(-1019886297514230,-679924198342820),(-10494513031680099,-10225422953944712),(0,1359848396685639),(-2152720621883098,-1170016448216404)]),((848,3573,1,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-8610882487532389,-8341792409797002),(-1019886297514230,-679924198342820),(-10494513031680099,-10225422953944712),(0,1359848396685639),(-2152720621883098,-1109043473869331)]),((848,3626,0,0),[(74279496396298625,74869016208967662),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-339962099171410,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1094654292915897)]),((848,3639,0,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-56764090279318)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L3161S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3161S8O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3161S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L3177S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3177S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3177S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L3177S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3177S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3177S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L3216S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3216S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3216S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L3266S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3266S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3266S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L3267S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3267S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3267S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L3267S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3267S7O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3267S7O0.localLedger at h
  simp at h
theorem linksP848L3316S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3316S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3316S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L3348S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3348S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3348S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L3368S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3368S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3368S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L3545S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3545S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3545S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L3559S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3559S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3559S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L3573S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3573S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3573S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L3573S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3573S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3573S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L3626S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3626S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3626S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L3639S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3639S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3639S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0010
