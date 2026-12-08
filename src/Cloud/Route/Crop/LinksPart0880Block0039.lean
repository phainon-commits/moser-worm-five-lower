import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0039
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0039
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,22439,2,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,2719696793371278),(-11910903401111434,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((880,22509,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,15032755223060435),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-254068591394270)]),((880,22509,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-97330353994850)]),((880,22509,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-125452991795972)]),((880,22509,3,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-451209521770756)]),((880,22509,4,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-9922286743890313),(5439393586742556,8159090380113834),(-4305441243766195,-1351412794295604)]),((880,22509,5,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-64941186050742)]),((880,22509,6,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-10019008931791484,-8610882487532389),(319323227979077,5439393586742556),(-8610882487532389,-7078259255750203),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((880,22514,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-5082884316784265),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((880,22514,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4931748557321294),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((880,22514,3,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-5639761976756001),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((880,22514,4,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-5488921653428586),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((880,22514,5,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6905770669445972),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((880,22804,4,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(-6458161865649292,-5343528884210437),(16318180760227669,19037877553598947),(-8610882487532389,-7140950803715081),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((880,22872,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-10783996129104160,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,11218749272656522),(-6458161865649292,-4305441243766195)]),((880,22872,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-10784031437325239,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L22439S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22439S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22439S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L22509S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22509S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22509S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L22509S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22509S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22509S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L22509S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22509S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22509S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L22509S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22509S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22509S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L22509S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22509S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22509S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L22509S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22509S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22509S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L22509S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22509S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22509S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L22514S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22514S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22514S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L22514S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22514S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22514S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L22514S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22514S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22514S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L22514S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22514S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22514S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L22514S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22514S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22514S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L22804S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22804S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22804S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L22872S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22872S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22872S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L22872S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L22872S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L22872S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0039
