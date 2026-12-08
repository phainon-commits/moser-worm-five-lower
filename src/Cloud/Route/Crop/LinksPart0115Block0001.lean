import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0115Block0001
import Cloud.Route.Crop.Target0115
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0115Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((115,354,2,0),[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4611557035334060),(0,5439393586742556),(0,2152720621883097)]),((115,354,5,0),[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12249324053238384,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]),((115,354,8,0),[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-5056747586274828),(0,5439393586742556),(0,2152720621883097)]),((115,354,9,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4635149412198017),(0,5439393586742556),(0,2152720621883097)]),((115,395,0,0),[(71921417145622478,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,16998104958570488),(-4305441243766195,-3767261088295421),(5655974935414535,8159090380113834),(-8610882487532389,-7672596776558496),(2719696793371278,5439393586742556),(0,2152720621883097)]),((115,395,1,0),[(70742377520284405,73100456770960552),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-8610882487532389,-6072790646975048),(0,5439393586742556),(0,2152720621883097)]),((115,471,0,0),[(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6206038829294045,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6734094892802490),(5439393586742556,6799241983428195),(0,538180155470774)]),((115,471,1,0),[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6424193195243871),(5439393586742556,6799241983428195),(0,2152720621883097)]),((115,471,2,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5901275558766270),(5439393586742556,6799241983428195),(0,2152720621883097)]),((115,472,0,0),[(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-11401011615908070,-8610882487532389),(5439393586742556,6799241983428195),(0,538180155470774)]),((115,472,1,0),[(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-11517466055360586,-8610882487532389),(5439393586742556,6799241983428195),(0,538180155470774)]),((115,472,2,0),[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-11138371053127047,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]),((115,472,3,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12395372546562277,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]),((115,472,4,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-11999429758266731,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]),((115,472,5,0),[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6208773414987784),(5439393586742556,6799241983428195),(0,2152720621883097)]),((115,472,6,0),[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6093576380551230,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6253364095330334),(5439393586742556,6799241983428195),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0115.rows batchQueries = true := by native_decide
theorem linksP115L354S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L354S2O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L354S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP115L354S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L354S5O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L354S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP115L354S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L354S8O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L354S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP115L354S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L354S9O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L354S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP115L395S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L395S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L395S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP115L395S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L395S1O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L395S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP115L471S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L471S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L471S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP115L471S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L471S1O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L471S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP115L471S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L471S2O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L471S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP115L472S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP115L472S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S1O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP115L472S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S2O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP115L472S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S3O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP115L472S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S4O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP115L472S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S5O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP115L472S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S6O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0115Block0001
