import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0191
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0191
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,29109,8,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,12379916066049770),(-16998104958570491,-16318180760227671),(-9546121603430357,-9149062643003164),(-16039335885699399,-14958332363542032),(-10763603109415486,-10247410608189444),(-2719696793371279,-1359848396685640),(-3229080932824647,-2552739708273369)]),((768,29109,11,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(8842797190035550,10611356628042660),(-19037877553598949,-18357953355256130),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1153288998336440)]),((768,29109,12,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(8842797190035550,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1275621896310571)]),((768,29111,0,0),[(74869016208967662,75458536021636699),(350174768725407793,350616908584909570),(10611356628042660,12379916066049770),(-16998104958570491,-16318180760227671),(-9418152720738551,-9149062643003164),(-14278408165199213,-13598483966856393),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-3229080932824647,-2514763194487560)]),((768,29111,5,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1400804672128901)]),((768,29111,6,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1400814039616126)]),((768,29111,7,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1381622940596005)]),((768,29111,8,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1381632308083230)]),((768,29142,1,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10162613952101552,-8610882487532389),(-14958332363542032,-14278408165199213),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,29142,3,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-14958332363542032,-14278408165199213),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2378386271435437)]),((768,29143,4,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9677026472791240,-8610882487532389),(-14958332363542032,-14278408165199213),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,29149,0,0),[(71626657239287959,71921417145622478),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-10400339160592080,-9687242798473938),(-13938446066027803,-13598483966856393),(-10763603109415486,-9979458680151886),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,29149,1,0),[(71626657239287959,71921417145622478),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-10297396961173556,-9687242798473938),(-13938446066027803,-13598483966856393),(-10763603109415486,-10075450924625452),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,29149,2,0),[(71331897332953441,71626657239287959),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-10348580911370577,-9687242798473938),(-13938446066027803,-13598483966856393),(-10763603109415486,-10025494115254897),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,29149,3,0),[(70742377520284405,71921417145622478),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-10733036278024597,-9687242798473938),(-13938446066027803,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,29202,5,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-254389968263679)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L29109S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29109S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29109S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L29109S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29109S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29109S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L29109S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29109S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29109S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L29111S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29111S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29111S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L29111S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29111S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29111S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L29111S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29111S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29111S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L29111S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29111S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29111S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L29111S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29111S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29111S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L29142S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29142S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29142S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L29142S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29142S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29142S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L29143S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29143S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29143S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L29149S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29149S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29149S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L29149S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29149S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29149S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L29149S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29149S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29149S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L29149S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29149S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29149S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L29202S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29202S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29202S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0191
