import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0030
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,14188,3,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,21757574346970226),(-12570355766772101,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]),((880,14188,5,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,21757574346970226),(-12568408770581196,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]),((880,14188,7,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(16318180760227669,19037877553598947),(-12539064035985190,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]),((880,14188,8,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(16318180760227669,19037877553598947),(-11904410291312676,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]),((880,14188,10,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(16318180760227669,19037877553598947),(-12326780922797574,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]),((880,14188,11,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(19037877553598947,21757574346970226),(-12570355766772101,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]),((880,14188,12,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(19037877553598947,21757574346970226),(-11959106328643106,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]),((880,14188,14,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(19037877553598947,21757574346970226),(-12559485878711479,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]),((880,14253,1,0),[(66026219018932111,68384298269608258),(346637649849393573,350174768725407793),(6189958033024885,7074237752028440),(10878787173485113,12238635570170752),(-12403045239175436,-11839963420357035),(8159090380113834,10002148175362550),(-12535979970960367,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]),((880,14319,0,0),[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(6189958033024885,7074237752028440),(12397289278563685,13598483966856391),(-12266753344084278,-11839963420357035),(8159090380113834,9857048680552136),(-12257423326808247,-11183530988462496),(5439393586742556,6799241983428195),(-3229080932824647,-2464414391805438)]),((880,14319,1,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-12467353759550525,-11839963420357035),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]),((880,15078,0,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5158672332465537),(5439393586742556,6119317785085375),(-1076360310941549,-538180155470775)]),((880,15606,0,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(-8252693555057074,-7534522176590841),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(5439393586742556,5779355685913965),(-2152720621883098,-1614540466412324)]),((880,15606,2,0),[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-8610882487532389,-6500545421886460),(5439393586742556,6119317785085375),(-2152720621883098,-1076360310941549)]),((880,15661,0,0),[(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12458456808414662,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,7479166181771014),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L14188S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14188S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14188S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L14188S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14188S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14188S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L14188S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14188S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14188S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L14188S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14188S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14188S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L14188S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14188S10O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14188S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L14188S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14188S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14188S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L14188S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14188S12O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14188S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L14188S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14188S14O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14188S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L14253S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14253S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14253S0O0.localLedger at h
  simp at h
theorem linksP880L14253S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14253S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14253S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L14319S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14319S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14319S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L14319S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14319S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14319S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L15078S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L15078S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L15078S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L15606S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L15606S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L15606S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L15606S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L15606S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L15606S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L15661S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L15661S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L15661S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0030
