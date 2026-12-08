import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0022
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,13138,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(-7261233663138833,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-5225605190415487),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292)]),((784,13181,0,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(14148475504056880,15032755223060435),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-7169011471985332,-4305441243766195)]),((784,13181,1,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-7443282851020016,-4305441243766195)]),((784,13181,3,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-8527949961402257,-4305441243766195)]),((784,13181,4,0),[(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-16317110704956207,-12916323731298583),(0,2719696793371278),(-7710024932053677,-4305441243766195)]),((784,13181,5,0),[(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-16344083303556484,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]),((784,13181,6,0),[(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-15982857864068411,-12916323731298583),(2719696793371278,5439393586742556),(-7682658178414013,-4305441243766195)]),((784,13181,7,0),[(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8142100280303603,-4305441243766195)]),((784,13181,9,0),[(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-8168696017687061,-4305441243766195)]),((784,13181,12,0),[(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-8527949961402257,-4305441243766195)]),((784,13248,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,15917034942063990),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-11288612577848008,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2237995740395402)]),((784,13248,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,15917034942063990),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12905151921918943,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1767055408225179)]),((784,13248,2,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11924476890100359,-10763603109415486),(-10878787173485114,-8577378588608513),(-14275218986159085,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3255340881819887)]),((784,13248,3,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9132474264279691),(0,2719696793371278),(-4305441243766195,-1756190564196141)]),((784,13252,1,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-16591635726721905,-12916323731298583),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]),((784,13338,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-806483003991297)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L13138S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13138S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13138S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L13181S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13181S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13181S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L13181S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13181S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13181S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L13181S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13181S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13181S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L13181S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13181S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13181S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L13181S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13181S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13181S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L13181S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13181S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13181S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L13181S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13181S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13181S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L13181S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13181S9O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13181S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L13181S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13181S12O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13181S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L13248S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13248S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13248S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L13248S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13248S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13248S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L13248S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13248S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13248S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L13248S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13248S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13248S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L13252S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13252S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13252S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L13338S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13338S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13338S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0022
