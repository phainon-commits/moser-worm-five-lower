import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0010
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1845,4,0),[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6119317785085375),(-9768990697758086,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,1847,0,0),[(58951981266903670,61310060517579817),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-5112711476972357),(6459279884256785,6799241983428195),(-10573528867286299,-9065041326627117),(1359848396685639,2719696793371278),(-2152720621883098,-46017420704501)]),((625,1847,5,0),[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(6119317785085375,6799241983428195),(-10635648998530457,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,1847,7,0),[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(0,3537118876014220),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(6119317785085375,6799241983428195),(-10337638245139977,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,1847,9,0),[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(6119317785085375,6799241983428195),(-10635648998530457,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,1847,12,0),[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(6119317785085375,6799241983428195),(-9950404337659854,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1847,13,0),[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(6119317785085375,6799241983428195),(-9741995040727717,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1847,16,0),[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(6119317785085375,6799241983428195),(-10635669174656787,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1847,19,0),[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(6119317785085375,6799241983428195),(-10635648998530457,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,1847,21,0),[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(6119317785085375,6799241983428195),(-10576887471744407,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1894,1,0),[(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-9687242798473938,-8927061842683591),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,1894,3,0),[(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-9687242798473938,-8927061842683591),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,1905,0,0),[(62489100142917890,63078619955586927),(310382181370247816,311266461089251372),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5785436671310825),(4079545190056917,5439393586742556),(-10763603109415486,-9726665508172087),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1845S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1845S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1845S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1847S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1847S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1847S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1847S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1847S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S10O0.localLedger at h
  simp at h
theorem linksP625L1847S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S11O0.localLedger at h
  simp at h
theorem linksP625L1847S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1847S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1847S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S16O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1847S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S17O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S17O0.localLedger at h
  simp at h
theorem linksP625L1847S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S19O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1847S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1847S21O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1847S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1894S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1894S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1894S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1894S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1894S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1894S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1905S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1905S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1905S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0010
