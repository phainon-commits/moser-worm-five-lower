import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0040
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0040
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,5414,5,0),[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7316718010548038,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((113,5414,6,0),[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7258527179906769,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,5414,7,0),[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7325537860058280,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((113,5414,8,0),[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7267793786500046,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,5437,1,0),[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10399006095102378,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,5437,3,0),[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10735995683411735,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,5437,4,0),[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10727362463070050,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,5451,0,0),[(64847179393594037,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10328144657125480,-9687242798473938),(4759469388399736,5099431487571146),(-2152720621883098,-1076360310941549)]),((113,5451,1,0),[(64847179393594037,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10369444467148318,-9687242798473938),(4759469388399736,5099431487571146),(-2152720621883098,-1076360310941549)]),((113,5451,8,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10294935473761220,-9687242798473938),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,5456,0,0),[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-7060114432995512),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5456,1,0),[(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-6568819992237396),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5456,2,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6798327032127899),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5456,3,0),[(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6532380466932416),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5458,0,0),[(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6898284606001372),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((113,5458,2,0),[(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6784530164597457),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L5414S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5414S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5414S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L5414S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5414S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5414S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L5414S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5414S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5414S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L5414S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5414S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5414S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L5437S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5437S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5437S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L5437S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5437S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5437S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L5437S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5437S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5437S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L5451S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5451S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5451S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L5451S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5451S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5451S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L5451S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5451S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5451S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L5456S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5456S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5456S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L5456S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5456S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5456S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L5456S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5456S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5456S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L5456S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5456S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5456S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L5458S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5458S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5458S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L5458S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5458S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5458S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0040
