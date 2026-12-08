import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0006
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,1467,0,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(2719696793371278,3059658892542687),(-10225422953944712,-9687242798473938),(-1699810495857050,-1359848396685640),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2190488889222136)]),((848,1539,3,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-385513172134497)]),((848,1542,1,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-293514359522512)]),((848,1542,2,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-252777319309110)]),((848,1545,3,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-2152720621883098,-1192141732465750)]),((848,1566,1,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2225010241373827)]),((848,1581,1,0),[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-9666407345157871,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,1589,1,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-400011160054928)]),((848,1589,2,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-384317736649407)]),((848,1589,6,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-14981494376425)]),((848,1589,7,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-47247443834728)]),((848,1653,1,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(4079545190056917,4419507289228326),(-10617066786179956,-9687242798473938),(-849905247928525,-679924198342820),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2420733798875587)]),((848,1654,0,0),[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-10763603109415486,-10225422953944712),(-849905247928525,-679924198342820),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2196024353596130)]),((848,1691,1,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-2152720621883098,-613124376725861)]),((848,1698,2,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(2719696793371278,4079545190056917),(-10512991120807215,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-612450638221606)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L1467S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1467S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1467S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L1539S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1539S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1539S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L1542S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1542S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1542S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L1542S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1542S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1542S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L1545S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1545S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1545S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L1566S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1566S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1566S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L1581S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1581S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1581S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L1589S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1589S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1589S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L1589S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1589S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1589S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L1589S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1589S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1589S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L1589S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1589S7O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1589S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L1653S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1653S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1653S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L1654S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1654S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1654S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L1669S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1669S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1669S0O0.localLedger at h
  simp at h
theorem linksP848L1691S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1691S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1691S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L1698S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1698S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1698S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0006
