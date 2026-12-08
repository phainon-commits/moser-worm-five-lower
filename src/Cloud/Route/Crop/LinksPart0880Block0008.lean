import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0008
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,11232,12,0),[(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-10755558599617092,-9687242798473938),(10878787173485113,12238635570170752),(-10763603109415486,-9479959041160671),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,11232,14,0),[(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-10755587422654707,-9687242798473938),(10878787173485113,12238635570170752),(-10763603109415486,-9479915806604249),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11248,0,0),[(74279496396298625,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-10565610458277471,-8610882487532389),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11248,1,0),[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-10607361348838987,-8610882487532389),(12238635570170752,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11438,3,0),[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-86394893523654)]),((880,11438,4,0),[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-94364463424249)]),((880,11463,0,0),[(67794778456939221,68384298269608258),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(14862796784070680,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,11898673470999342),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-3003996788056191)]),((880,11463,1,0),[(67205258644270184,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(14489233643331432,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,12238635570170752),(-11839963420357035,-11004074432814798),(1078932046472762,2719696793371278),(-3213015692233890,-2152720621883098)]),((880,11463,2,0),[(67205258644270184,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(14235170816544685,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11478,1,0),[(68384298269608258,69563337894946331),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(15109092522796079,16318180760227669),(-12298535066510646,-11839963420357035),(12238635570170752,12918559768513571),(-12907321576075425,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11478,2,0),[(68384298269608258,69563337894946331),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(14881690285227424,16318180760227669),(-12378143575827809,-11839963420357035),(12238635570170752,12918559768513571),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11478,3,0),[(68384298269608258,69563337894946331),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(15109104052011125,16318180760227669),(-12298530743055004,-11839963420357035),(12238635570170752,12918559768513571),(-12907322296651365,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11483,1,0),[(68384298269608258,69563337894946331),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(13786908450370079,16318180760227669),(-12378143575827809,-11839963420357035),(12238635570170752,12918559768513571),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11507,2,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-11286316822901959,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11508,2,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(19037877553598947,21757574346970226),(-11496601058430964,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2584182760007759)]),((880,11508,5,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-11766984930267302,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L11232S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11232S12O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11232S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L11232S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11232S14O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11232S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11248S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11248S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11248S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11248S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11248S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11248S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11438S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11438S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11438S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11438S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11438S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11438S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11463S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11463S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11463S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11463S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11463S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11463S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L11463S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11463S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11463S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L11478S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11478S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11478S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L11478S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11478S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11478S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L11478S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11478S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11478S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L11483S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11483S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11483S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L11507S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11507S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11507S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L11508S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11508S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11508S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L11508S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11508S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11508S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0008
