import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0019
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,1435,3,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6485812526209465),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1437,1,0),[(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-7707582179615791,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((113,1437,4,0),[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-7876608398526499,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1451,0,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5381801554707744,-5112711476972357),(2719696793371278,5439393586742556),(-8610882487532389,-6828857834721769),(0,2719696793371278),(-2152720621883098,0)]),((113,1625,3,0),[(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-11687705724154893,-8610882487532389),(10878787173485113,13598483966856391),(-16014426296016427,-15069044353181680),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195)]),((113,1625,6,0),[(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-16984684682040889,-15069044353181680),(0,2719696793371278),(-5381801554707744,-4305441243766195)]),((113,1625,7,0),[(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-16984685402616829,-15069044353181680),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]),((113,1625,8,0),[(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,19037877553598947),(-12629565491793066,-8610882487532389),(10878787173485113,13598483966856391),(-16014426296016427,-15069044353181680),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195)]),((113,1625,9,0),[(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(19037877553598947,21757574346970226),(-12553650654746288,-8610882487532389),(10878787173485113,13598483966856391),(-15794448152361501,-15069044353181680),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195)]),((113,1725,0,0),[(64847179393594037,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-15606524829414346,-12916323731298583),(2719696793371278,5439393586742556),(-3767261088295421,-3229080932824647)]),((113,1725,1,0),[(64847179393594037,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-14566975140387073,-12916323731298583),(0,2719696793371278),(-3767261088295421,-3229080932824647)]),((113,1725,2,0),[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-15742490303604512,-12916323731298583),(0,5439393586742556),(-4305441243766195,-3229080932824647)]),((113,1725,3,0),[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-9577924943134936),(0,5439393586742556),(-4305441243766195,-3229080932824647)]),((113,1725,4,0),[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-9865987425092540),(0,5439393586742556),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L1435S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1435S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1435S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L1437S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1437S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1437S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L1437S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1437S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1437S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L1451S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1451S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1451S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L1460S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1460S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1460S5O0.localLedger at h
  simp at h
theorem linksP113L1625S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1625S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1625S2O0.localLedger at h
  simp at h
theorem linksP113L1625S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1625S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1625S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L1625S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1625S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1625S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L1625S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1625S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1625S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L1625S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1625S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1625S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L1625S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1625S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1625S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L1725S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1725S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1725S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L1725S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1725S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1725S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L1725S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1725S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1725S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L1725S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1725S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1725S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L1725S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1725S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1725S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0019
