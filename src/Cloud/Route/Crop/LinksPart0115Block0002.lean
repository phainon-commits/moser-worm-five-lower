import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0115Block0002
import Cloud.Route.Crop.Target0115
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0115Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((115,472,7,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-5606285459717861),(5439393586742556,6799241983428195),(0,2152720621883097)]),((115,472,8,0),[(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-5653326818833641),(5439393586742556,6799241983428195),(0,2152720621883097)]),((115,472,9,0),[(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,2152720621883097)]),((115,652,0,0),[(71921417145622478,73100456770960552),(91965090776369723,95502209652383943),(9727076909039105,10611356628042660),(19037877553598947,20397725950284586),(-5381801554707744,-4305441243766195),(10878787173485113,12238635570170752),(-10011456575360369,-8610882487532389),(6799241983428195,7479166181771014),(0,269090077735387)]),((115,821,0,0),[(73100456770960552,75458536021636699),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8409882872995172,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(0,1076360310941548)]),((115,821,1,0),[(70742377520284405,75458536021636699),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-6588723740862554,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-5053038061333756),(8159090380113834,9518938776799473),(0,2152720621883097)]),((115,821,2,0),[(70742377520284405,75458536021636699),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-7254475381394016,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0115.rows batchQueries = true := by native_decide
theorem linksP115L472S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S7O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP115L472S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S8O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP115L472S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S9O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP115L652S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L652S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L652S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP115L821S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L821S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L821S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP115L821S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L821S1O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L821S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP115L821S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L821S2O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L821S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0115Block0002
