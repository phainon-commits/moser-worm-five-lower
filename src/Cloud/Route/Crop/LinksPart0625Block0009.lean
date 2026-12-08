import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0009
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1792,1,0),[(60131020892241743,61310060517579817),(310382181370247816,310824321229749594),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5650891632443131,-5381801554707744),(458959316009535,2719696793371278),(-9149062643003164,-8879972565267777),(0,2719696793371278),(-2152720621883098,0)]),((625,1797,0,0),[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(11218749272656522,11558711371827932),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-10353860571285736,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,1797,1,0),[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-10618523790731403,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,1797,2,0),[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-9842433238753423,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,1797,4,0),[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-9934925645884567,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,1797,8,0),[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-10426736739591934,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1798,1,0),[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5381801554707744,-5112711476972357),(2719696793371278,4079545190056917),(-10299759009106119,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,1799,0,0),[(58362461454234633,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-10607774959428765,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,1823,3,0),[(58951981266903670,61310060517579817),(309497901651244261,309940041510746038),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6189071787913905,-5919981710178518),(5439393586742556,8115188930658258),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)]),((625,1829,0,0),[(60131020892241743,61310060517579817),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6189071787913905,-5919981710178518),(5439393586742556,8096526013802434),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)]),((625,1829,1,0),[(60131020892241743,61310060517579817),(310382181370247816,310824321229749594),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6189071787913905,-5919981710178518),(5439393586742556,8032606604435150),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)]),((625,1843,2,0),[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-9879006070607373,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1843,4,0),[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10582832943828477,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1843,8,0),[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10523628262839094,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1792S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1792S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1792S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1797S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1797S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1797S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1797S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1797S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1797S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1797S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1797S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1797S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1797S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1797S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1797S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1797S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1797S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1797S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1798S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1798S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1798S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1799S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1799S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1799S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1823S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1823S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1823S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1829S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1829S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1829S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1829S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1829S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1829S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1843S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1843S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1843S1O0.localLedger at h
  simp at h
theorem linksP625L1843S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1843S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1843S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1843S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1843S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1843S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1843S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1843S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1843S5O0.localLedger at h
  simp at h
theorem linksP625L1843S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1843S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1843S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0009
