import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0012
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,11730,4,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(-10493293456901007,-8610882487532389),(13598483966856391,14278408165199210),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,11730,5,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(-10493327323970205,-8610882487532389),(13598483966856391,14278408165199210),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11735,0,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9394602497567104,-8610882487532389),(14958332363542030,15638256561884849),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11737,3,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10562520628645125,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-84968873737643)]),((880,11751,13,0),[(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-10763603109415486,-8716523964423573),(0,2719696793371278),(-3887319128025774,-2152720621883098)]),((880,11758,5,0),[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-10703598589132282,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((880,11758,13,0),[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-10703598589132282,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,11760,0,0),[(67794778456939221,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,17678029156913308),(-10037284899367324,-8610882487532389),(12238635570170752,12918559768513571),(-10494513031680099,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((880,11760,6,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-10484270404975578,-9090565567587232),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,-962523003304489)]),((880,11761,1,0),[(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(17678029156913308,19037877553598947),(-10214306628912481,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((880,11761,2,0),[(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,17678029156913308),(-9916550238828955,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11761,3,0),[(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(17678029156913308,19037877553598947),(-10214306628912481,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11761,4,0),[(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9916549518253014,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11761,5,0),[(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10214306628912481,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11761,6,0),[(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9916547356525193,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L11730S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11730S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11730S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L11730S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11730S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11730S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11735S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11735S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11735S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11737S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11737S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11737S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11737S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11737S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11737S7O0.localLedger at h
  simp at h
theorem linksP880L11751S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11751S13O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11751S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11758S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11758S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11758S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11758S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11758S13O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11758S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11760S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11760S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11760S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L11760S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11760S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11760S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L11761S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11761S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11761S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L11761S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11761S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11761S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L11761S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11761S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11761S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L11761S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11761S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11761S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L11761S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11761S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11761S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L11761S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11761S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11761S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0012
