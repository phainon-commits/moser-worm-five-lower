import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0882Block0002
import Cloud.Route.Crop.Target0882
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0882Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((882,2722,12,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-5356846568740528,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,-1627870400733399),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,2722,16,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6186859980064910,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,-1401225488478083),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,2805,0,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-6733147335440891),(5439393586742556,6799241983428195),(0,1076360310941548)]),((882,2805,3,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-5726515717097965),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,2810,0,0),[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-5424258609690830),(6799241983428195,7479166181771014),(0,2152720621883097)]),((882,2810,1,0),[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5283455188636957),(6799241983428195,7479166181771014),(0,2152720621883097)]),((882,2810,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-5250975948700301),(6799241983428195,8159090380113834),(0,2152720621883097)]),((882,2810,3,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4907377958441727),(6799241983428195,8159090380113834),(0,2152720621883097)]),((882,2810,4,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6351856017741076),(6799241983428195,8159090380113834),(0,2152720621883097)]),((882,2845,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-6453555223662447,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(0,1076360310941548)]),((882,2930,6,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-5621424760225229),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,3088,0,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-7834724201416013,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(0,538180155470774)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0882.rows batchQueries = true := by native_decide
theorem linksP882L2722S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2722S8O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2722S8O0.localLedger at h
  simp at h
theorem linksP882L2722S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2722S11O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2722S11O0.localLedger at h
  simp at h
theorem linksP882L2722S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2722S12O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2722S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP882L2722S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2722S16O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2722S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP882L2722S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2722S17O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2722S17O0.localLedger at h
  simp at h
theorem linksP882L2805S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2805S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2805S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP882L2805S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2805S3O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2805S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP882L2810S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2810S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2810S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP882L2810S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2810S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2810S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP882L2810S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2810S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2810S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP882L2810S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2810S3O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2810S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP882L2810S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2810S4O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2810S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP882L2845S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2845S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2845S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP882L2930S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2930S4O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2930S4O0.localLedger at h
  simp at h
theorem linksP882L2930S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L2930S6O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L2930S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP882L3088S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3088S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3088S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0882Block0002
