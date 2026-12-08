import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0175
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0175
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,28688,4,0),[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-3757315699166306,-2152720621883098)]),((768,28689,2,0),[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4226113759065780,-2152720621883098)]),((768,28696,0,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9418152720738551),(-15298294462713442,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2454399106810107)]),((768,28700,2,0),[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-3556224571484660,-2152720621883098)]),((768,28701,2,0),[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4221649791115131,-2152720621883098)]),((768,28708,0,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(-13598483966856393,-13258521867684984),(-9687242798473938,-9418152720738551),(-14618370264370623,-14278408165199213),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2435401122142007)]),((768,28722,0,0),[(73689976583629588,74279496396298625),(349290489006404238,349732628865906015),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9418152720738551),(-14808014998203346,-13598483966856393),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4106872852451817,-2267551603741939)]),((768,28722,1,0),[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-15628660201726857,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-3939744630568068,-2152720621883098)]),((768,28722,9,0),[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-3240349299380296)]),((768,28722,10,0),[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-3240359387443462)]),((768,28731,3,0),[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-3729621804049709,-2152720621883098)]),((768,28742,2,0),[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-3505904591840154,-2152720621883098)]),((768,28773,7,0),[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-3173740700603516)]),((768,28773,8,0),[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2423457575930221)]),((768,28773,9,0),[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2998405118758848)]),((768,28773,10,0),[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2998382060328755)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L28688S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28688S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28688S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L28689S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28689S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28689S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L28696S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28696S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28696S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L28700S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28700S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28700S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L28701S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28701S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28701S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L28708S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28708S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28708S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L28722S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28722S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28722S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L28722S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28722S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28722S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L28722S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28722S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28722S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L28722S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28722S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28722S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L28731S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28731S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28731S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L28742S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28742S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28742S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L28773S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28773S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28773S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L28773S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28773S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28773S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L28773S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28773S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28773S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L28773S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28773S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28773S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0175
