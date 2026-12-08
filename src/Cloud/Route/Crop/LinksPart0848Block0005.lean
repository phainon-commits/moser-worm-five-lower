import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0005
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,1301,0,0),[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(4079545190056917,5439393586742556),(-8879972565267777,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1298828765046426)]),((848,1305,13,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(4079545190056917,4759469388399736),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,679924198342819),(-2152720621883098,-1398476491265536)]),((848,1309,2,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(-679924198342820,-339962099171410),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-2152720621883098,-1246916312573681)]),((848,1310,2,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(-339962099171410,0),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-2152720621883098,-1094233476566716)]),((848,1310,3,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(-339962099171410,0),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1145889404004685)]),((848,1319,1,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(-679924198342820,-339962099171410),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1167019572880367)]),((848,1342,5,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(2719696793371278,4079289205454098),(-11366257517727637,-10763603109415486),(-2719696793371279,-1359848396685640),(-11756350670539184,-10365636943879353),(2719696793371278,5439393586742556),(-4305441243766195,-3522072154214443)]),((848,1345,0,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-11550118233522933,-10763603109415486),(-2719696793371279,-1359848396685640),(-12378143575827809,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((848,1345,2,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-12916323731298583,-11839963420357035),(2719696793371278,5087270462533355),(-4305231556167544,-2152720621883098)]),((848,1381,0,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-11032693187150874,-10763603109415486),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2195187044353409)]),((848,1443,4,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-10604117315955400,-9687242798473938),(-2719696793371279,-2039772595028460),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-3437779901284815)]),((848,1446,4,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-10559161303611077,-9687242798473938),(-2719696793371279,-2039772595028460),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-3483035673220336)]),((848,1461,2,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2407686330323139)]),((848,1461,5,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2806640405473531)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L1294S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1294S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1294S3O0.localLedger at h
  simp at h
theorem linksP848L1301S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1301S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1301S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L1305S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1305S13O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1305S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L1309S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1309S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1309S1O0.localLedger at h
  simp at h
theorem linksP848L1309S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1309S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1309S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L1310S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1310S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1310S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L1310S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1310S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1310S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L1319S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1319S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1319S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L1342S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1342S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1342S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L1345S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1345S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1345S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L1345S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1345S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1345S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L1381S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1381S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1381S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L1443S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1443S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1443S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L1446S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1446S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1446S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L1461S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1461S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1461S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L1461S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1461S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1461S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0005
