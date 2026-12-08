import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0241Block0006
import Cloud.Route.Crop.Target0241
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0241Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((241,359,0,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6169777286246339,-4305441243766195),(0,5439393586742556),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,359,1,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6740663663074988,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,359,2,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-7311549319327697,-4305441243766195),(0,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,359,5,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8248203646372571,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,1176,0,0),[(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10427758516275391),(5439393586742556,6119317785085375),(-5381801554707744,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0241.rows batchQueries = true := by native_decide
theorem linksP241L359S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L359S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L359S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP241L359S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L359S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L359S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP241L359S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L359S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L359S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP241L359S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L359S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L359S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP241L1176S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L1176S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L1176S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0241Block0006
