import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0039
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0039
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,5222,2,0),[(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-6458161865649292,-4377836067344219),(0,2719696793371278),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,5223,1,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,7516377611530217),(12238635570170752,13598483966856391),(-6458161865649292,-4579617506776748),(0,1359848396685639),(-10628133391472301,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,5223,3,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10519247161121588,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,5264,0,0),[(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(7074237752028440,7958517471031995),(10878787173485113,13598483966856391),(-6458161865649292,-4403853902823494),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5270,2,0),[(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4420464619401117),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5273,0,0),[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,7958517471031995),(13598483966856391,16318180760227669),(-6458161865649292,-4454695579448835),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5273,2,0),[(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4580154335852331),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5325,7,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7421704483909418,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6848821391149977),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5325,8,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7460280516877623,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6672013672659113),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5325,9,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7498854388118006,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6634160377359109),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5325,10,0),[(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8252738951341318,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5842901701836145),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5325,11,0),[(61310060517579817,66026219018932111),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4912694367729845),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5325,12,0),[(61310060517579817,66026219018932111),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-5293304020590061),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5362,0,0),[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-8272164958118003,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9745301763718116),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5414,3,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7201551960876919,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((113,5414,4,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7210372530963102,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L5222S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5222S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5222S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L5223S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5223S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5223S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L5223S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5223S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5223S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L5264S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5264S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5264S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L5270S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5270S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5270S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L5273S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5273S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5273S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L5273S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5273S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5273S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L5325S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5325S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5325S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L5325S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5325S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5325S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L5325S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5325S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5325S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L5325S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5325S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5325S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L5325S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5325S11O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5325S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L5325S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5325S12O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5325S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L5362S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5362S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5362S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L5414S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5414S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5414S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L5414S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5414S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5414S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0039
