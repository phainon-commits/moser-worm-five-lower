import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0864Block0003
import Cloud.Route.Crop.Target0864
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0864Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((864,3987,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-11874198703860394,-8610882487532389),(-1699810495857050,-1359848396685640),(-2152720621883098,0)]),((864,4321,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-11815588498021825,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1699810495857050,-1359848396685640),(-4305441243766195,-2152720621883098)]),((864,4321,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-11815588498021825,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((864,4321,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-11815588498021825,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((864,4321,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-11815588498021825,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0864.rows batchQueries = true := by native_decide
theorem linksP864L3986S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3986S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3986S0O0.localLedger at h
  simp at h
theorem linksP864L3987S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3987S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3987S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP864L4321S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L4321S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L4321S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP864L4321S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L4321S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L4321S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP864L4321S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L4321S2O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L4321S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP864L4321S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L4321S3O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L4321S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0864Block0003
