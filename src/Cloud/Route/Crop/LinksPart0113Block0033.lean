import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0033
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0033
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,3731,7,0),[(62489100142917890,63668139768255964),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(16998104958570488,17338067057741898),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10686803405113922,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]),((113,3744,0,0),[(63078619955586927,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-5919981710178518,-5785436671310825),(4759469388399736,5439393586742556),(-9336449136874735,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((113,3744,1,0),[(62489100142917890,63078619955586927),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-5919981710178518,-5785436671310825),(4759469388399736,5439393586742556),(-9299972141620855,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((113,3744,2,0),[(62489100142917890,63668139768255964),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-9481368487700054,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((113,3747,3,0),[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4953050943846727),(2719696793371278,4079545190056917),(-10175554775414823,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,3747,4,0),[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4391397306542157),(4079545190056917,5439393586742556),(-10174634599938959,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,3747,5,0),[(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5175311872080775),(2719696793371278,4079545190056917),(-10527915689684350,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,3747,6,0),[(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4445066523157546),(4079545190056917,5439393586742556),(-10587067768630086,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,3747,9,0),[(61310060517579817,62489100142917890),(91965090776369723,95502209652383943),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5155292110729218),(4079545190056917,5439393586742556),(-10443160106425059,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,3748,2,0),[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-10437092857007065,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,3757,4,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7372351517176901,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8674691648780794),(4079545190056917,4419507289228326),(-2152720621883098,-1614540466412324)]),((113,3757,5,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16998104958570488,17678029156913308),(-7430308160637547,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8619504178659026),(4079545190056917,4419507289228326),(-2152720621883098,-1614540466412324)]),((113,3757,6,0),[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7498027166938451,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(4079545190056917,4419507289228326),(-2152720621883098,-1614540466412324)]),((113,3757,10,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9659760752683812,-8610882487532389),(4079545190056917,4419507289228326),(-2152720621883098,-1614540466412324)]),((113,3757,11,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16998104958570488,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9600787376571291,-8610882487532389),(4079545190056917,4419507289228326),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L3731S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3731S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3731S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L3744S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3744S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3744S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L3744S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3744S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3744S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L3744S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3744S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3744S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L3747S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3747S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3747S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L3747S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3747S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3747S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L3747S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3747S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3747S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L3747S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3747S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3747S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L3747S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3747S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3747S8O0.localLedger at h
  simp at h
theorem linksP113L3747S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3747S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3747S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L3748S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3748S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3748S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L3757S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3757S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3757S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L3757S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3757S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3757S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L3757S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3757S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3757S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L3757S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3757S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3757S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L3757S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3757S11O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3757S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0033
