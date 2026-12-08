import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0001
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,402,1,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,7074237752028440),(0,1359848396685639),(-10763603109415486,-8756265889263311),(-4079545190056918,-2719696793371279),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((848,492,5,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-784253236230596)]),((848,492,6,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-918789808330990)]),((848,495,1,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,1047933590093586),(-10136426060700348,-9687242798473938),(-4079545190056918,-3399620991714099),(-10763603109415486,-10173828275461674),(0,1359848396685639),(-2152720621883098,-1385965851788671)]),((848,523,2,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-2152720621883098,-1215958208447166)]),((848,524,5,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-2152720621883098,-1215456687592662)]),((848,524,6,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1236141540537190)]),((848,558,3,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,1359848396685639),(-10698893948817546,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((848,576,4,0),[(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(14148475504056880,21222713256085320),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-3048555042481424)]),((848,576,5,0),[(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(14148475504056880,21222713256085320),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2858230039924986)]),((848,577,0,0),[(70742377520284405,73100456770960552),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-41448969242496)]),((848,578,2,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,10611356628042660),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-348824327554145)]),((848,592,0,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-11785417983398144,-10763603109415486),(-3399620991714099,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((848,594,1,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-3198639481647382)]),((848,596,0,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-11252946951102995,-10763603109415486),(-3399620991714099,-2719696793371279),(-12791983308754556,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L402S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L402S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L402S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L492S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L492S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L492S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L492S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L492S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L492S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L495S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L495S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L495S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L523S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L523S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L523S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L524S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L524S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L524S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L524S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L524S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L524S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L558S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L558S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L558S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L562S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L562S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L562S3O0.localLedger at h
  simp at h
theorem linksP848L576S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L576S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L576S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L576S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L576S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L576S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L577S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L577S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L577S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L578S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L578S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L578S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L592S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L592S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L592S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L594S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L594S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L594S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L596S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L596S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L596S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0001
