import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0015
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,11791,23,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(12238635570170752,13598483966856391),(-10763603109415486,-9132038315835761),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((880,11791,24,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(12238635570170752,13598483966856391),(-10763603109415486,-8999174200492987),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((880,11791,25,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(12238635570170752,13598483966856391),(-10763603109415486,-8703415246916193),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((880,11791,36,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-10763603109415486,-8698980822579099),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((880,11794,0,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,7295307681779328),(16998104958570488,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-8667264672563305),(3739583090885507,4079545190056917),(-4305441243766195,-3229080932824647)]),((880,11802,17,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-434497924561480)]),((880,11803,2,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(19037877553598947,21757574346970226),(-10385393695012673,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,11803,6,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-10542550587033454,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((880,11809,0,0),[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-9956332876209325,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2494602920827628)]),((880,11809,1,0),[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-9956332876209325,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2553926496847174)]),((880,11815,2,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-252818392137712)]),((880,11829,0,0),[(70152857707615368,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-10225422953944712),(13598483966856391,14278408165199210),(-11570873342621648,-11301783264886261),(2719696793371278,4079545190056917),(-4305441243766195,-2938364569678625)]),((880,11829,1,0),[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14278408165199210),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2870720503275520)]),((880,11831,0,0),[(70152857707615368,70742377520284405),(346637649849393573,347521929568397128),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2415336685082146)]),((880,11831,1,0),[(70152857707615368,70742377520284405),(346637649849393573,347521929568397128),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2458907750469060)]),((880,11831,2,0),[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2189039090430093)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L11791S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11791S23O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11791S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L11791S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11791S24O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11791S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11791S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11791S25O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11791S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11791S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11791S36O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11791S36O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11794S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11794S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11794S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11802S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11802S17O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11802S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11803S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11803S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11803S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11803S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11803S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11803S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L11809S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11809S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11809S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L11809S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11809S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11809S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L11815S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11815S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11815S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L11829S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11829S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11829S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L11829S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11829S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11829S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L11831S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11831S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11831S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L11831S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11831S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11831S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L11831S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11831S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11831S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0015
