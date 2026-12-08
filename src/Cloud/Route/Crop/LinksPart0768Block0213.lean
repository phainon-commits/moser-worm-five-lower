import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0213
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0213
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30113,14,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1151222386539432)]),((768,30117,0,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13938446066027803,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-352538896526800)]),((768,30117,4,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2233429450661218)]),((768,30125,15,0),[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2342385576878148)]),((768,30131,0,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-12918559768513574,-12238635570170754),(-8476337448664696,-8341792409797002),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1105055806615272)]),((768,30131,1,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-12918559768513574,-12238635570170754),(-8476337448664696,-8341792409797002),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1083284325152653)]),((768,30131,16,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1082199858362382)]),((768,30131,17,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1125324887242201)]),((768,30140,0,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-8610882487532389,-8341792409797002),(-13258521867684984,-12918559768513574),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1106955244794112)]),((768,30141,1,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1084904179866625)]),((768,30159,16,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1098883353109983)]),((768,30161,8,0),[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3286664317948174)]),((768,30161,9,0),[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1105762691612784)]),((768,30166,0,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8341792409797002),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1110912647858675)]),((768,30168,0,0),[(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-11558711371827934,-11218749272656524),(-8610882487532389,-8072702332061615),(-12578597669342164,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1106923539452735)]),((768,30171,2,0),[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1166191631124871)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30113S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30113S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30113S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30117S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30117S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30117S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30117S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30117S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30117S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30125S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30125S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30125S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30131S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30131S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30131S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30131S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30131S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30131S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30131S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30131S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30131S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30131S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30131S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30131S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30140S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30140S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30140S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30141S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30141S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30141S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30159S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30159S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30159S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30161S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30161S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30161S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30161S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30161S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30161S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30166S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30166S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30166S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30168S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30168S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30168S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30171S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30171S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30171S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0213
