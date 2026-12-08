import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0007
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,10525,22,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-227075816667662)]),((880,10525,30,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-226983582947294)]),((880,11137,0,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(-10898148148283180,-10763603109415486),(10878787173485113,11218749272656522),(-12634662125419369,-11839963420357035),(4079545190056917,5439393586742556),(-4173763196421285,-3229080932824647)]),((880,11138,0,0),[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(-10898148148283180,-10763603109415486),(10878787173485113,11218749272656522),(-12581183861428180,-11839963420357035),(4079545190056917,5439393586742556),(-4143591961221664,-3229080932824647)]),((880,11145,2,0),[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(-11301783264886261,-10763603109415486),(10878787173485113,11558711371827932),(-12916323731298583,-10763603109415486),(666183265519749,2719696793371278),(-3583343447000834,-2152720621883098)]),((880,11145,3,0),[(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(-11301783264886261,-10763603109415486),(10878787173485113,11558711371827932),(-12916323731298583,-10763603109415486),(776628822205443,2719696793371278),(-3537622183007829,-2152720621883098)]),((880,11151,0,0),[(73100456770960552,74279496396298625),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(10538825074313703,10878787173485113),(-11009259697281769,-10763603109415486),(10878787173485113,11387564227708712),(-12402710171363160,-11839963420357035),(3514523400663029,4079545190056917),(-3611972649688043,-3229080932824647)]),((880,11157,0,0),[(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(10538825074313703,10878787173485113),(-11032693187150874,-10763603109415486),(11558711371827932,11898673470999342),(-12666541846173629,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11175,0,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-10225422953944712,-9687242798473938),(10878787173485113,11558711371827932),(-12109053498092422,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2399759274403027)]),((880,11175,1,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(9518938776799473,10198862975142293),(-10225422953944712,-9687242798473938),(10878787173485113,11558711371827932),(-12109053498092422,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2417184962369219)]),((880,11217,1,0),[(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(8499052479285243,8839014578456653),(-10749634744811234,-9687242798473938),(10878787173485113,11218749272656522),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,11217,4,0),[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-8637851483252963),(2719696793371278,4079545190056917),(-4305441243766195,-2260481312614937)]),((880,11217,5,0),[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9117543930795032),(4079545190056917,5439393586742556),(-4305441243766195,-2758485035953924)]),((880,11217,8,0),[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-8742603048857780),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((880,11232,3,0),[(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(0,3537118876014220),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8762764043093652),(2719696793371278,4079545190056917),(-4305441243766195,-2351157147800385)]),((880,11232,5,0),[(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-10755591746110349,-9687242798473938),(10878787173485113,12238635570170752),(-10763603109415486,-9479910041996726),(4079545190056917,5439393586742556),(-4305441243766195,-2262398044616346)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L10525S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10525S22O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10525S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L10525S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10525S30O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10525S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11137S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11137S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11137S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11138S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11138S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11138S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11145S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11145S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11145S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11145S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11145S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11145S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11151S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11151S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11151S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11157S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11157S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11157S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L11175S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11175S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11175S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L11175S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11175S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11175S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L11217S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11217S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11217S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L11217S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11217S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11217S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L11217S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11217S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11217S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L11217S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11217S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11217S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L11232S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11232S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11232S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L11232S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11232S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11232S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0007
