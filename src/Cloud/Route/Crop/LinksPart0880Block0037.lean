import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0037
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0037
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,21119,0,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-9049678647578231),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195)]),((880,21119,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-11686544876314942,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-9414648920228455),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195)]),((880,21119,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-11867268925041767,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195)]),((880,21119,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-11816552628630052,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8650793747718115),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195)]),((880,21266,0,0),[(74279496396298625,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-4579748651597897),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(-2152720621883098,-1076360310941549)]),((880,21266,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7727282005249821,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4563863554992236),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)]),((880,21431,0,0),[(74869016208967662,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-9565305496691075,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9157426367943144),(8159090380113834,8499052479285243),(-2152720621883098,-1614540466412324)]),((880,21468,0,0),[(74279496396298625,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-4624358787490838),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(-1076360310941549,0)]),((880,21468,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-7743376789454132,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4421580791532764),(8159090380113834,9518938776799473),(-1076360310941549,0)]),((880,21969,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-11418325614603503,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(9518938776799473,9858900875970883),(-4305441243766195,-2152720621883098)]),((880,21980,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-11418325614603503,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(9518938776799473,9858900875970883),(-4305441243766195,-2152720621883098)]),((880,21980,2,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-10447180199596435,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L21119S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21119S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21119S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L21119S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21119S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21119S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L21119S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21119S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21119S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L21119S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21119S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21119S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L21119S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21119S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21119S4O0.localLedger at h
  simp at h
theorem linksP880L21266S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21266S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21266S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L21266S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21266S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21266S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L21431S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21431S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21431S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L21468S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21468S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21468S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L21468S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21468S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21468S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L21468S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21468S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21468S3O0.localLedger at h
  simp at h
theorem linksP880L21969S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21969S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21969S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L21980S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21980S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21980S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L21980S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21980S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21980S1O0.localLedger at h
  simp at h
theorem linksP880L21980S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21980S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21980S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L21980S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L21980S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L21980S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0037
