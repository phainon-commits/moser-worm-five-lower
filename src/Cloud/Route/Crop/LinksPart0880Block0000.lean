import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0000
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,60,0,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(16318180760227669,21757574346970226),(-14609350770288898,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-7534522176590841,-6458161865649292)]),((880,63,0,0),[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,5439393586742556),(-13185045955016407,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)]),((880,63,1,0),[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,5439393586742556),(-13185045955016407,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)]),((880,63,2,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(0,3537118876014220),(0,5439393586742556),(-13700832771988014,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,64,0,0),[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-14068927461915723,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)]),((880,64,1,0),[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-14068927461915723,-8610882487532389),(0,5439393586742556),(-16469921082904620,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)]),((880,64,2,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-14191254595282330,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,64,3,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-12070686792434897,-8610882487532389),(0,10878787173485113),(-8610882487532389,-2796167554756059),(0,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,64,4,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-10579155124228781,-8610882487532389),(0,10878787173485113),(-8610882487532389,-5025703013035468),(0,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,64,5,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-15168777827937695,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,64,6,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-15097007743699979,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,126,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(13598483966856391,16318180760227669),(-12204335614976744,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292)]),((880,126,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(13598483966856391,16318180760227669),(-12204335614976744,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-9185438037049449),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L60S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L60S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L60S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L63S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L63S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L63S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L63S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L63S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L63S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L63S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L63S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L63S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L63S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L63S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L63S3O0.localLedger at h
  simp at h
theorem linksP880L63S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L63S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L63S4O0.localLedger at h
  simp at h
theorem linksP880L63S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L63S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L63S5O0.localLedger at h
  simp at h
theorem linksP880L64S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L64S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L64S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L64S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L64S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L64S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L64S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L64S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L64S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L64S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L64S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L64S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L64S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L64S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L64S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L64S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L64S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L64S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L64S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L64S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L64S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L126S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L126S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L126S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L126S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L126S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L126S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0000
