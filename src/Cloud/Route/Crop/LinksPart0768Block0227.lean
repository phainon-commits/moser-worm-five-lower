import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0227
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0227
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30393,9,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-7756007765113041,-7534522176590841),(-14958332363542032,-14278408165199213),(-9419335546144683,-8700115729685196),(-3399620991714099,-2719696793371279),(-1076360310941549,-761854853699846)]),((768,30393,10,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-423880958655932)]),((768,30393,11,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-7878013521610239,-7534522176590841),(-14278408165199213,-13598483966856393),(-9536754116205427,-8629875428168905),(-3399620991714099,-2719696793371279),(-1076360310941549,-633983609047960)]),((768,30393,26,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-158178668704238)]),((768,30393,36,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-59252959577388)]),((768,30393,39,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-52671939513904)]),((768,30393,40,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-231583739750675)]),((768,30394,1,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-332288550874322)]),((768,30397,0,0),[(73100456770960552,75458536021636699),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8395199697058063,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9418152720738551),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,30397,8,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-8157367122752418,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-1076360310941549,-340814405400889)]),((768,30397,11,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-8189126507324635,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,-254289087632026)]),((768,30397,12,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(-14958332363542032,-13781708053808362),(-7928215326800523,-7534522176590841),(-14950895119117392,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,-512809397185960)]),((768,30397,25,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8517003692291955,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((768,30407,0,0),[(70742377520284405,71921417145622478),(344426950551884685,344869090411386463),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8343757780674386,-7534522176590841),(-14278408165199213,-13598483966856393),(-9418152720738551,-9149062643003164),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,30407,1,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-13598483966856393,-12918559768513574),(-8539428015556558,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,30407,3,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-8511070469998872,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30393S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30393S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30393S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30393S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30393S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S36O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S36O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30393S39O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S39O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S39O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30393S40O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S40O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S40O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30394S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30394S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30394S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30397S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30397S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30397S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30397S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30397S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30397S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30397S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30397S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30397S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30397S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30397S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30397S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30397S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30397S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30397S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30407S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30407S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30407S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30407S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30407S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30407S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30407S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30407S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30407S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0227
