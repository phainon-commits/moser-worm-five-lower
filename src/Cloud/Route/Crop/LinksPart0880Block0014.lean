import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0014
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,11766,14,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10235913098484753,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11776,0,0),[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-9418152720738551,-9149062643003164),(10878787173485113,12238635570170752),(-12409769653851055,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11777,19,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-9274720278366203),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,11777,20,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8659413277116932),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,11781,0,0),[(69563337894946331,70152857707615368),(341774111394874020,342216251254375798),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3529313942415256,-2152720621883098)]),((880,11781,5,0),[(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9355214375514091),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((880,11781,6,0),[(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9460036557561065),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((880,11786,0,0),[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2236473884009321)]),((880,11786,1,0),[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12261912514916810,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2171753194196334)]),((880,11786,2,0),[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12332829437241117,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11786,3,0),[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12329643050432760,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11786,4,0),[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12349486991254865,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11791,17,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-10763603109415486,-9099585016632959),(2719696793371278,4079545190056917),(-2152720621883098,-482295167838718)]),((880,11791,18,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-10763603109415486,-8968357329250787),(4079545190056917,5439393586742556),(-2152720621883098,-396024933952750)]),((880,11791,20,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-10458710855794384,-9687242798473938),(12238635570170752,13598483966856391),(-10763603109415486,-9727285203480813),(4079545190056917,5439393586742556),(-2152720621883098,-1084479040061801)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L11766S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11766S14O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11766S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L11776S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11776S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11776S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11777S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11777S19O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11777S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11777S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11777S20O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11777S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11781S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11781S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11781S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11781S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11781S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11781S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11781S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11781S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11781S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11786S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11786S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11786S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L11786S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11786S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11786S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L11786S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11786S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11786S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L11786S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11786S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11786S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L11786S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11786S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11786S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L11791S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11791S17O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11791S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L11791S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11791S18O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11791S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L11791S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11791S19O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11791S19O0.localLedger at h
  simp at h
theorem linksP880L11791S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11791S20O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11791S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0014
