import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0224
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0224
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30353,1,0),[(71921417145622478,73100456770960552),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8465525747111259,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9198296714705517),(-4079545190056918,-2719696793371279),(-2152720621883098,-1397981455594495)]),((768,30354,2,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8557282446207276,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-2152720621883098,-1341114322955703)]),((768,30354,3,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-2152720621883098,-1277694993291042)]),((768,30357,2,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-2152720621883098,-1138718232246031)]),((768,30357,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-2152720621883098,-1101681349486476)]),((768,30361,2,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7938157293193922),(-15638256561884852,-15298294462713442),(-9687242798473938,-8709339101722051),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,30361,7,0),[(71921417145622478,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8756340829161111),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,30361,11,0),[(71921417145622478,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8768911997016968),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((768,30361,15,0),[(71921417145622478,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8962884554983606),(-4079545190056918,-2719696793371279),(-4305441243766195,-3447916243038130)]),((768,30362,2,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2255062581543285)]),((768,30365,1,0),[(71921417145622478,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-7948482966275571,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9168542692975376),(-4079545190056918,-2719696793371279),(-2152720621883098,-1183543820345145)]),((768,30365,2,0),[(71921417145622478,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-7948484407427452,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9168516752241522),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,30365,7,0),[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8500014673345633,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8651117286315346),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,30368,1,0),[(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8597680815728700,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((768,30376,2,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8254334306473318,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-101501047537765)]),((768,30376,4,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8254306204011643,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-82095216887411)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30353S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30353S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30353S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30354S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30354S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30354S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30354S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30354S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30354S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30357S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30357S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30357S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30357S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30357S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30357S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30361S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30361S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30361S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30361S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30361S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30361S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30361S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30361S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30361S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30361S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30361S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30361S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30362S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30362S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30362S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30365S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30365S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30365S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30365S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30365S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30365S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30365S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30365S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30365S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30368S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30368S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30368S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30376S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30376S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30376S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30376S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30376S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30376S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0224
