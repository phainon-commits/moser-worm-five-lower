import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0012
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,10242,1,0),[(74279496396298625,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-12358933741833238,-8610882487532389),(-10878787173485114,-5439393586742557),(-11941520672818150,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,0)]),((784,10264,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-8610882487532389,-5343332887554654),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]),((784,10264,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-8610882487532389,-6247933114467696),(-5439393586742557,0),(-11896689320111512,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((784,10295,4,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12542885250197021,-8610882487532389),(-8159090380113836,-5439393586742557),(-16862734409891099,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((784,10295,5,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-11837851412275783,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8903081795963709),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((784,10358,0,0),[(74279496396298625,75458536021636699),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-11993684606294087,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9430442503689688),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((784,10549,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12435497097226357,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((784,10551,0,0),[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12039832451243797,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((784,10551,1,0),[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12039832451243797,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((784,10551,3,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12843244360577197,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((784,10551,4,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12241724859371144,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((784,10589,0,0),[(70742377520284405,75458536021636699),(351943328163414903,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11674201410456245,-8610882487532389),(-16318180760227671,-10878787173485114),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]),((784,10589,1,0),[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-11791111974479021,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]),((784,10590,0,0),[(66026219018932111,75458536021636699),(351943328163414903,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11489127965353290,-8610882487532389),(-8136489876031810,-5439393586742557),(-13454503886769358,-12916323731298583),(0,3174313558476119),(-6704149197872209,-4305441243766195)]),((784,10590,2,0),[(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-15869560267810696,-12916323731298583),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L10242S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10242S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10242S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L10264S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10264S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10264S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L10264S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10264S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10264S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L10295S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10295S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10295S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L10295S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10295S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10295S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L10358S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10358S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10358S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L10549S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10549S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10549S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L10551S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10551S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10551S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L10551S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10551S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10551S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L10551S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10551S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10551S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L10551S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10551S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10551S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L10589S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10589S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10589S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L10589S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10589S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10589S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L10590S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10590S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10590S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L10590S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10590S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10590S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L10590S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10590S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10590S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0012
