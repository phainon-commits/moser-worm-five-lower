import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0290
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0290
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,35876,1,0),[(70742377520284405,71921417145622478),(343542670832881130,343763740762632019),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-9518938776799475,-8839014578456656),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-161119339116926)]),((768,35876,2,0),[(70742377520284405,71921417145622478),(343763740762632019,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-9518938776799475,-8839014578456656),(-8879972565267777,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,-165820376551960)]),((768,35876,3,0),[(70742377520284405,71921417145622478),(343542670832881130,343763740762632019),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-9518938776799475,-8839014578456656),(-8879972565267777,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,-171021493689618)]),((768,35876,4,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-8839014578456656,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-17050988477194)]),((768,35880,21,0),[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4104038106702365,-2152720621883098)]),((768,35887,7,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-260068827249808)]),((768,35888,14,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-8159090380113836,-5560757310076877),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2299558145861705)]),((768,35893,0,0),[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-7534522176590841,-7265432098855454),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-415231885643559)]),((768,35896,14,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-7998390776482180,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2251875474158987)]),((768,35896,15,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8515581275385647,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,35896,16,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-8472919576835491,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,35896,20,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-8459474350363954,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((768,35896,21,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-8378292103193004,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]),((768,35901,16,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-8561928719870842,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,0)]),((768,35901,17,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-8561895573377584,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-1076360310941549,0)]),((768,35916,3,0),[(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8278807227136419,-6458161865649292),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L35876S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35876S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35876S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L35876S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35876S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35876S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L35876S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35876S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35876S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L35876S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35876S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35876S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L35880S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35880S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35880S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L35887S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35887S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35887S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L35888S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35888S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35888S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L35893S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35893S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35893S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L35896S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35896S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35896S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L35896S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35896S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35896S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L35896S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35896S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35896S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L35896S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35896S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35896S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L35896S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35896S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35896S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L35901S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35901S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35901S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L35901S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35901S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35901S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L35916S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35916S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35916S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0290
