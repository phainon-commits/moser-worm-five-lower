import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0020
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0020
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,12729,9,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-16754850500673454,-8610882487532389),(-5439393586742557,0),(-16189023287522208,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]),((784,12729,12,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-172760964009693),(0,5439393586742556),(-8610882487532389,0)]),((784,12729,14,0),[(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]),((784,12729,15,0),[(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-821151047833657),(0,5439393586742556),(-8610882487532389,0)]),((784,12729,16,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-776102801768966),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]),((784,12729,18,0),[(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-1130392697830888),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]),((784,12753,0,0),[(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(14148475504056880,15917034942063990),(-19037877553598949,-16318180760227671),(-11725331317457737,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]),((784,12753,1,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-13787893477680579,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]),((784,12753,2,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-16606468782454612,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]),((784,12753,3,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-14872136168833936,-8610882487532389),(-10878787173485114,-5439393586742557),(-14290924659355592,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]),((784,12753,4,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-14257893458248606,-8610882487532389),(-5439393586742557,0),(-13779651530074521,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]),((784,12753,6,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-14682723415418018,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]),((784,12753,7,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-15746807994639265,-8610882487532389),(-10878787173485114,-5439393586742557),(-15924069675972568,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]),((784,12753,8,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-12728321865573927,-8610882487532389),(-5439393586742557,0),(-13105020232229765,-8610882487532389),(0,2719696793371278),(-4305441243766195,-606108128794388)]),((784,12753,9,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-16051755012031836,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L12729S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12729S9O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12729S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L12729S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12729S12O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12729S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L12729S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12729S14O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12729S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L12729S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12729S15O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12729S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L12729S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12729S16O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12729S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L12729S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12729S18O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12729S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L12753S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12753S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12753S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L12753S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12753S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12753S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L12753S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12753S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12753S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L12753S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12753S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12753S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L12753S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12753S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12753S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L12753S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12753S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12753S5O0.localLedger at h
  simp at h
theorem linksP784L12753S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12753S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12753S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L12753S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12753S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12753S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L12753S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12753S8O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12753S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L12753S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L12753S9O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L12753S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0020
