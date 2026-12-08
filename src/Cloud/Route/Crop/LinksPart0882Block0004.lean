import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0882Block0004
import Cloud.Route.Crop.Target0882
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0882Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((882,3974,4,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,13598483966856391),(-8480984983336157,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,3974,5,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(13598483966856391,16318180760227669),(-8553432408957830,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,3974,6,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,13598483966856391),(-4305441243766195,-1128479568709181),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,3974,7,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(13598483966856391,16318180760227669),(-4305441243766195,-896366205642327),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,3976,0,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,15032755223060435),(19037877553598947,21757574346970226),(-4305441243766195,-441614332548666),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,3976,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,-1205176951227211),(5439393586742556,10878787173485113),(-8407629632029606,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,3976,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-3693252174610945,0),(5439393586742556,10878787173485113),(-4305441243766195,-875604971648119),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,3976,6,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4152164653184357,0),(10878787173485113,16318180760227669),(-4305441243766195,-409395220526487),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,3976,8,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4092932590309240,0),(16318180760227669,21757574346970226),(-4305441243766195,-505582741079896),(5439393586742556,8159090380113834),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0882.rows batchQueries = true := by native_decide
theorem linksP882L3974S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3974S4O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3974S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP882L3974S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3974S5O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3974S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP882L3974S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3974S6O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3974S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP882L3974S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3974S7O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3974S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP882L3976S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3976S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3976S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP882L3976S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3976S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3976S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP882L3976S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3976S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3976S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP882L3976S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3976S6O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3976S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP882L3976S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3976S8O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3976S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0882Block0004
