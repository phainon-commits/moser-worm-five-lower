import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0866Block0000
import Cloud.Route.Crop.Target0866
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0866Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((866,140,1,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4311494081665380),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((866,414,6,0),[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-5286671839634810),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((866,527,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-5212841628783549),(-1359848396685640,0),(0,538180155470774)]),((866,538,4,0),[(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-7922957284163575,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0866.rows batchQueries = true := by native_decide
theorem linksP866L140S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P866L140S1O0.localLedger k = some b → Target0866.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P866L140S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP866L414S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P866L414S6O0.localLedger k = some b → Target0866.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P866L414S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP866L527S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P866L527S0O0.localLedger k = some b → Target0866.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P866L527S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP866L538S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P866L538S4O0.localLedger k = some b → Target0866.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P866L538S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0866Block0000
