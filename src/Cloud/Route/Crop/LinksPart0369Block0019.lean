import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0019
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,2765,1,0),[(63668139768255964,64847179393594037),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9421366849720612,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2765,2,0),[(63668139768255964,64847179393594037),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5433540348378855),(8159090380113834,9518938776799473),(-9268511075487956,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2765,3,0),[(63668139768255964,64847179393594037),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9421366849720612,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2765,4,0),[(63668139768255964,64847179393594037),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9256963125467437,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2765,5,0),[(63668139768255964,64847179393594037),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9402440922646550,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2765,6,0),[(63668139768255964,64847179393594037),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9256963125467437,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2765,7,0),[(63668139768255964,64847179393594037),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9402440922646550,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2769,0,0),[(65436699206263074,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18697915454427537,18867896504013242),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9257630378788228,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2769,1,0),[(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18697915454427537,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9343348651503867,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2769,2,0),[(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18697915454427537,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9486979612547788,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2769,3,0),[(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18697915454427537,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9343348651503867,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2769,4,0),[(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18697915454427537,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9486979612547788,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2778,0,0),[(64847179393594037,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9633754446419583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-807270233206162)]),((369,2785,1,0),[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9055657986731499,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L2765S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2765S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2765S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L2765S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2765S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2765S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L2765S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2765S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2765S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L2765S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2765S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2765S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L2765S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2765S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2765S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L2765S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2765S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2765S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L2765S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2765S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2765S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L2769S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2769S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2769S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L2769S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2769S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2769S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L2769S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2769S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2769S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L2769S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2769S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2769S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L2769S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2769S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2769S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L2778S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2778S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2778S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L2785S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S0O0.localLedger at h
  simp at h
theorem linksP369L2785S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L2785S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0019
