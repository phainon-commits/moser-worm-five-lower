import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0042
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0042
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,5494,7,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4685641609492274),(0,2719696793371278),(-1076360310941549,0)]),((113,5501,0,0),[(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,7987514403238095),(-9979800953723567,-8610882487532389),(4079545190056917,4759469388399736),(-1076360310941549,0)]),((113,5501,1,0),[(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,8159090380113834),(-9776401821304887,-8610882487532389),(4079545190056917,4759469388399736),(-1076360310941549,0)]),((113,5505,1,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-11862357479432142,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]),((113,5505,2,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-11065673587654063,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]),((113,5505,3,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-11057041087888319,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]),((113,5505,4,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-5469573468853461),(0,2719696793371278),(-1076360310941549,0)]),((113,5505,5,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-5388139020103378),(0,2719696793371278),(-1076360310941549,0)]),((113,5505,6,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4768733382905230),(0,2719696793371278),(-1076360310941549,0)]),((113,5505,7,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5306705291929235),(0,2719696793371278),(-1076360310941549,0)]),((113,5505,8,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4687299654731087),(0,2719696793371278),(-1076360310941549,0)]),((113,5515,0,0),[(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5657373573314811),(4079545190056917,5439393586742556),(-10270482008648509,-9088563807624858),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]),((113,5515,1,0),[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10194706963334164,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((113,5515,2,0),[(63668139768255964,66026219018932111),(88427971900355503,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10599343500350387,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((113,5522,0,0),[(65731459112597592,66026219018932111),(90196531338362613,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7977381664364481),(3399620991714097,4079545190056917),(-1076360310941549,-941815272073856)]),((113,5522,1,0),[(65436699206263074,65731459112597592),(90196531338362613,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7965051168872711),(3399620991714097,4079545190056917),(-1076360310941549,-941815272073856)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L5494S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5494S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5494S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L5501S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5501S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5501S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L5501S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5501S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5501S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L5505S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5505S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5505S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L5505S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5505S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5505S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L5505S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5505S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5505S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L5505S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5505S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5505S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L5505S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5505S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5505S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L5505S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5505S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5505S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L5505S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5505S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5505S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L5505S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5505S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5505S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L5515S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5515S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5515S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L5515S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5515S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5515S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L5515S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5515S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5515S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L5522S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5522S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5522S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L5522S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5522S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5522S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0042
