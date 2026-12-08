import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0041
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0041
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,5463,0,0),[(63668139768255964,64847179393594037),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6390398183640084,-5381801554707744),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)]),((113,5463,4,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(-5997055233337426,-5381801554707744),(5439393586742556,6119317785085375),(-8610882487532389,-8172997135475184),(2719696793371278,3399620991714097),(-1908602463649525,-1076360310941549)]),((113,5463,5,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(-6275552790262434,-5381801554707744),(5439393586742556,6119317785085375),(-8610882487532389,-7783287329063918),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5463,6,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(-5939667124293739,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7809240312708559),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((113,5463,7,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(-6287143254263435,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7626679515909707),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5473,0,0),[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10062249252821764,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,5473,1,0),[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10618321308892156,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,5477,3,0),[(63668139768255964,66026219018932111),(90196531338362613,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10659780366197818,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5477,5,0),[(63668139768255964,66026219018932111),(90196531338362613,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10659780366197818,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,5477,7,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10320677328655329,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,5477,8,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10320677328655329,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,5494,1,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-11828082564252061,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]),((113,5494,3,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-5467915423614649),(0,2719696793371278),(-1076360310941549,0)]),((113,5494,4,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-5386481695440506),(0,2719696793371278),(-1076360310941549,0)]),((113,5494,5,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4848509786416501),(0,2719696793371278),(-1076360310941549,0)]),((113,5494,6,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4767076058242358),(0,2719696793371278),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L5463S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5463S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5463S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L5463S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5463S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5463S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L5463S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5463S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5463S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L5463S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5463S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5463S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L5463S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5463S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5463S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L5473S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5473S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5473S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L5473S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5473S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5473S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L5477S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5477S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5477S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L5477S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5477S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5477S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L5477S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5477S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5477S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L5477S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5477S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5477S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L5494S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5494S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5494S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L5494S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5494S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5494S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L5494S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5494S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5494S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L5494S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5494S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5494S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L5494S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5494S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5494S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0041
