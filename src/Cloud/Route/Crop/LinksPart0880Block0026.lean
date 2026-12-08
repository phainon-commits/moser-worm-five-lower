import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0026
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,12696,12,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3832152554606276,-2152720621883098)]),((880,12696,14,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-9687242798473938,-8662495900989875),(4079545190056917,5439393586742556),(-3805520067849858,-2152720621883098)]),((880,12696,15,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4150608209153137,-2152720621883098)]),((880,12696,19,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-9687242798473938,-8673719591837223),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((880,12753,2,0),[(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,17678029156913308),(-8500166714869053,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]),((880,12784,0,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(16318180760227669,17678029156913308),(-8478304440837946,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12784,8,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(16318180760227669,17678029156913308),(-8301851245709748,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,-68308437420134)]),((880,12784,24,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(20397725950284586,21757574346970226),(-8411723223946900,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,12844,0,0),[(71921417145622478,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-10365559121677793,-8610882487532389),(16318180760227669,16998104958570488),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-111329703364539)]),((880,12844,3,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10541469723122885,-8610882487532389),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,12844,14,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-10255202916408707,-8610882487532389),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-74828208528686)]),((880,12844,15,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-10350094120845373,-8610882487532389),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-94268626824178)]),((880,12844,18,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-10255201475256826,-8610882487532389),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((880,12844,19,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-10377323244480425,-8610882487532389),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-68114602492172)]),((880,12858,0,0),[(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(17678029156913308,19037877553598947),(-7534522176590841,-7265432098855454),(16318180760227669,16658142859399078),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2609405079648855)]),((880,12858,2,0),[(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(16948695516698644,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-672007680845835)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L12696S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12696S12O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12696S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L12696S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12696S14O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12696S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L12696S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12696S15O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12696S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L12696S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12696S19O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12696S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L12753S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12753S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12753S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L12784S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12784S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12784S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L12784S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12784S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12784S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L12784S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12784S24O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12784S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L12844S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12844S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12844S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L12844S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12844S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12844S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L12844S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12844S14O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12844S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L12844S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12844S15O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12844S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L12844S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12844S18O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12844S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L12844S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12844S19O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12844S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L12858S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12858S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12858S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L12858S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12858S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12858S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0026
