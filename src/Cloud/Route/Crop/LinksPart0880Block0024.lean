import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0024
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0024
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,12686,12,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10377207231754024,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-153488439908309)]),((880,12686,39,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-3786902547278279,-2152720621883098)]),((880,12688,0,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(10878787173485113,12238635570170752),(-10714968556895527,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-681868042013985)]),((880,12688,1,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(10878787173485113,12238635570170752),(-10699449512867578,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-693203422132091)]),((880,12692,3,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-400925570923269)]),((880,12692,4,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-377893802140926)]),((880,12692,5,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-400832616626960)]),((880,12692,6,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-377800847844617)]),((880,12692,7,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-448337306072404)]),((880,12692,8,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-425758058980620)]),((880,12692,9,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-448243631200155)]),((880,12692,10,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-425665104684311)]),((880,12692,12,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2198347490427913)]),((880,12692,13,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2175314280493689)]),((880,12692,18,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-400740382906592)]),((880,12692,19,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-377708614124249)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L12686S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12686S12O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12686S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L12686S39O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12686S39O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12686S39O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L12688S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12688S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12688S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L12688S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12688S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12688S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L12692S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L12692S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L12692S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L12692S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L12692S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L12692S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L12692S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L12692S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S10O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L12692S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S12O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L12692S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S13O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L12692S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S18O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L12692S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S19O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0024
