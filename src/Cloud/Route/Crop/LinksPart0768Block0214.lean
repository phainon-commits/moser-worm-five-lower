import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0214
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0214
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30171,3,0),[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1203590243006496)]),((768,30175,1,0),[(73100456770960552,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-8610882487532389,-8476337448664696),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1141820311669363)]),((768,30175,3,0),[(73100456770960552,74279496396298625),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-8610882487532389,-8476337448664696),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1144914464757352)]),((768,30181,1,0),[(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-8341792409797002),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-5928785707018072,-4305441243766195)]),((768,30181,3,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-700324874150860)]),((768,30181,13,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-237511197436235)]),((768,30181,14,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-82891453301530)]),((768,30182,1,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-700331359334323)]),((768,30182,7,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-82897938484993)]),((768,30182,10,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-151785718961193)]),((768,30183,6,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-940056886635344)]),((768,30183,7,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-560566288210537)]),((768,30183,12,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-534581599224520)]),((768,30183,19,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-421615467899379)]),((768,30183,20,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-53813331803464)]),((768,30184,2,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-560573493969941)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30171S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30171S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30171S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30175S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30175S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30175S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30175S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30175S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30175S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30181S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30181S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30181S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30181S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30181S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30181S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30181S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30181S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30181S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30181S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30181S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30181S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30182S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30182S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30182S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30182S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30182S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30182S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30182S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30182S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30182S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30183S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30183S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30183S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30183S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30183S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30183S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30183S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30183S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30183S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30183S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30183S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30183S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30183S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30183S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30183S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30184S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30184S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30184S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0214
