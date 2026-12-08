import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0007
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,1710,2,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-249093014525951)]),((848,1718,2,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(4079545190056917,5439393586742556),(-10354125022655855,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-476923994779131)]),((848,1719,1,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-862905541274875)]),((848,1731,0,0),[(73100456770960552,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-9464246162204762,-8610882487532389),(-1019886297514230,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]),((848,1731,1,0),[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-9621787841777705,-8610882487532389),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]),((848,1731,2,0),[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-9621787841777705,-8610882487532389),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((848,1736,3,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-10659294698014003,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]),((848,1736,5,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-10602207069137454,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((848,1789,9,0),[(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-297293059753861)]),((848,1789,12,0),[(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-422715787360338)]),((848,1792,6,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-101697764769489)]),((848,1792,8,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-207206655687644)]),((848,1819,0,0),[(70742377520284405,73100456770960552),(350174768725407793,351943328163414903),(0,3537118876014220),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2156979946266679)]),((848,1831,2,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-148502054400884)]),((848,1831,3,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(14148475504056880,21222713256085320),(4079545190056917,5439393586742556),(-10745280304403522,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9806416691525444),(2719696793371278,5439393586742556),(-4305441243766195,-3253238241225860)]),((848,1890,4,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,6799241983428195),(-12730219862600886,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L1710S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1710S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1710S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L1718S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1718S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1718S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L1719S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1719S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1719S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L1731S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1731S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1731S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L1731S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1731S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1731S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L1731S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1731S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1731S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L1736S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1736S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1736S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L1736S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1736S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1736S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L1789S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1789S9O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1789S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L1789S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1789S12O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1789S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L1792S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1792S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1792S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L1792S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1792S8O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1792S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L1819S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1819S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1819S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L1831S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1831S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1831S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L1831S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1831S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1831S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP848L1890S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1890S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1890S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0007
