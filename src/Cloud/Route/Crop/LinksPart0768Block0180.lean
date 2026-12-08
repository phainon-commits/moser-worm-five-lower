import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0180
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0180
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,28846,1,0),[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8879972565267777),(-13598483966856393,-12238635570170754),(-10898148148283180,-10763603109415486),(-2719696793371279,-1359848396685640),(-4071704423105666,-2152720621883098)]),((768,28846,3,0),[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2912292691003822)]),((768,28846,4,0),[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2808003735152729)]),((768,28854,0,0),[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9149062643003164,-8879972565267777),(-13598483966856393,-12238635570170754),(-10898148148283180,-10763603109415486),(-1359848396685640,0),(-3533120024532339,-2152720621883098)]),((768,28854,3,0),[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2966897935765764)]),((768,28854,4,0),[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2786925447744754)]),((768,28860,0,0),[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9149062643003164,-8879972565267777),(-13598483966856393,-12238635570170754),(-10898148148283180,-10763603109415486),(-2719696793371279,-1359848396685640),(-3857558621112169,-2152720621883098)]),((768,28860,2,0),[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-3130303662341513)]),((768,28860,3,0),[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2786080932742629)]),((768,28863,6,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3156075781425118)]),((768,28865,1,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4213046834962942,-2152720621883098)]),((768,28865,4,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2938314129362798)]),((768,28865,5,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2892953873915923)]),((768,28865,6,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3120903028623325)]),((768,28865,7,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2892952432764042)]),((768,28867,2,0),[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4002988139703277,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L28846S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28846S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28846S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L28846S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28846S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28846S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L28846S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28846S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28846S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L28854S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28854S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28854S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L28854S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28854S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28854S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L28854S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28854S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28854S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L28860S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28860S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28860S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L28860S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28860S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28860S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L28860S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28860S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28860S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L28863S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28863S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28863S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L28865S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28865S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28865S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L28865S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28865S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28865S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L28865S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28865S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28865S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L28865S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28865S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28865S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L28865S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28865S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28865S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L28867S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28867S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28867S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0180
