import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0190
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0190
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,28974,9,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2666097832910076)]),((768,28974,11,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2318951006145133)]),((768,28981,0,0),[(74869016208967662,75458536021636699),(350616908584909570,351059048444411348),(8842797190035550,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9418152720738551),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-3229080932824647,-2330690629365792)]),((768,28981,1,0),[(74869016208967662,75458536021636699),(350174768725407793,350616908584909570),(8842797190035550,10611356628042660),(-14958332363542032,-14278408165199213),(-9418152720738551,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-3229080932824647,-2423881995159104)]),((768,28981,2,0),[(74869016208967662,75458536021636699),(350174768725407793,350616908584909570),(8842797190035550,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9418152720738551),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-3229080932824647,-2340843544365736)]),((768,28981,3,0),[(74869016208967662,75458536021636699),(350616908584909570,351059048444411348),(8842797190035550,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9418152720738551),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2325713611345592)]),((768,28981,4,0),[(74869016208967662,75458536021636699),(350174768725407793,350616908584909570),(8842797190035550,10611356628042660),(-14958332363542032,-14278408165199213),(-9418152720738551,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2427931631944036)]),((768,28981,5,0),[(74869016208967662,75458536021636699),(350174768725407793,350616908584909570),(8842797190035550,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9418152720738551),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2333746591928941)]),((768,28985,1,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,-1417235965297370)]),((768,28985,3,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-1402609714859551)]),((768,28985,6,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3239550180662416)]),((768,28987,0,0),[(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-16011551918590254,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4146962094894818,-2152720621883098)]),((768,28987,1,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-15686374011095595,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4083554294445203,-2152720621883098)]),((768,28987,4,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2711977623609965)]),((768,28987,5,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-15505991515364510,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-3150647682866241)]),((768,29109,7,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,12379916066049770),(-17678029156913310,-16998104958570491),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2229946186565425)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L28974S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28974S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28974S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L28974S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28974S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28974S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L28981S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28981S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28981S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L28981S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28981S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28981S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L28981S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28981S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28981S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L28981S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28981S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28981S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L28981S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28981S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28981S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L28981S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28981S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28981S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L28985S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28985S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28985S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L28985S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28985S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28985S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L28985S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28985S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28985S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L28987S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28987S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28987S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L28987S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28987S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28987S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L28987S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28987S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28987S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L28987S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28987S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28987S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L29109S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29109S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29109S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0190
