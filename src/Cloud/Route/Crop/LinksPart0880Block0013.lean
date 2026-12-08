import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0013
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,11761,7,0),[(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10214306628912481,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11761,8,0),[(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-9872189422211385,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11765,0,0),[(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-10187039314752588,-8610882487532389),(12918559768513571,13258521867684981),(-10494513031680099,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11765,2,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-9737976388708221,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,-368071631497616)]),((880,11765,3,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10575340395200413,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,11765,5,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10566016863107845,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,11765,6,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10755843227113541,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11766,2,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(17870327997114431,19015168242549926),(-9004681562405307,-8645860684830279),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,-1032427516432564)]),((880,11766,3,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10667290208648451,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]),((880,11766,4,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-10600950384697433,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11766,5,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10600950384697433,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11766,8,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-10022513813165489,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-107637472246035)]),((880,11766,10,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10580381544479306,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((880,11766,11,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10600950384697433,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11766,13,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10760676850521606,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L11761S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11761S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11761S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L11761S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11761S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11761S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11761S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11761S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11761S9O0.localLedger at h
  simp at h
theorem linksP880L11765S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11765S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11765S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11765S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11765S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11765S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11765S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11765S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11765S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11765S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11765S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11765S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11765S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11765S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11765S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11766S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11766S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11766S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L11766S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11766S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11766S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L11766S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11766S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11766S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L11766S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11766S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11766S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L11766S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11766S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11766S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L11766S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11766S10O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11766S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L11766S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11766S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11766S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L11766S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11766S13O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11766S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0013
