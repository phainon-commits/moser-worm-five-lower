import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0045
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0045
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,5926,1,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12647899105444136,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((113,5926,2,0),[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12093144982768698,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((113,5926,3,0),[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12273555580961458,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((113,5969,1,0),[(66026219018932111,68384298269608258),(88427971900355503,91965090776369723),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10700152794985388,-8610882487532389),(5439393586742556,6119317785085375),(-2152720621883098,-1076360310941549)]),((113,5969,2,0),[(66026219018932111,68384298269608258),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10507622109475449,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]),((113,6037,1,0),[(68384298269608258,70742377520284405),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-9883106147708131,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((113,6037,2,0),[(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-8961911056888155,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((113,6037,3,0),[(68384298269608258,70742377520284405),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-10238609493653652,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((113,6074,0,0),[(67205258644270184,68384298269608258),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21604548516815641),(-5381801554707744,-4453627685905192),(5439393586742556,8159090380113834),(-9734997527770693,-8610882487532389),(5439393586742556,5779355685913965),(-1076360310941549,0)]),((113,6074,1,0),[(66026219018932111,68384298269608258),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-9903721825362382,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((113,6178,1,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12479236056807379,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]),((113,6178,2,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5607506115360863),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]),((113,6187,0,0),[(69563337894946331,70742377520284405),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-11147044625721393,-8610882487532389),(6799241983428195,7479166181771014),(-2152720621883098,-1076360310941549)]),((113,6187,1,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12275275595731144,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]),((113,6187,2,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6419587273832968,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4962769351554622),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L5926S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5926S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5926S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L5926S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5926S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5926S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L5926S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5926S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5926S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L5969S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5969S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5969S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L5969S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5969S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5969S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L6037S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6037S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6037S0O0.localLedger at h
  simp at h
theorem linksP113L6037S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6037S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6037S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L6037S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6037S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6037S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L6037S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6037S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6037S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L6074S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6074S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6074S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L6074S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6074S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6074S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L6178S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6178S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6178S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L6178S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6178S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6178S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L6187S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6187S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6187S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L6187S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6187S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6187S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L6187S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6187S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6187S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0045
