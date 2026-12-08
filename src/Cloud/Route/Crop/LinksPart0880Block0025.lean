import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0025
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0025
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,12692,20,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-829237351036593)]),((880,12692,21,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-806205582254251)]),((880,12692,22,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-448152118055727)]),((880,12692,23,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-425572870963942)]),((880,12692,24,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-470965552328135)]),((880,12692,25,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-448386305236350)]),((880,12693,5,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-38898130413554)]),((880,12693,6,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-7037144633744)]),((880,12694,9,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-4083489442610569,-2152720621883098)]),((880,12694,11,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-3707771059233647,-2152720621883098)]),((880,12695,4,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4191166546533326,-2152720621883098)]),((880,12695,6,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4209699039143940,-2152720621883098)]),((880,12695,9,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3810463939376800,-2152720621883098)]),((880,12695,11,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3808585397900232,-2152720621883098)]),((880,12696,7,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4190982799668529,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L12692S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S20O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L12692S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S21O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L12692S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S22O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L12692S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S23O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L12692S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S24O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L12692S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12692S25O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12692S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L12693S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12693S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12693S4O0.localLedger at h
  simp at h
theorem linksP880L12693S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12693S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12693S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L12693S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12693S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12693S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L12694S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12694S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12694S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L12694S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12694S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12694S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L12695S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12695S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12695S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L12695S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12695S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12695S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L12695S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12695S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12695S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L12695S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12695S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12695S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L12696S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12696S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12696S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0025
