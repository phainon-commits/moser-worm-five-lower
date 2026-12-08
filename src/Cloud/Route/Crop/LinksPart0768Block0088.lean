import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0088
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0088
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27201,7,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-117071252457481)]),((768,27201,8,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-420474075609818)]),((768,27204,1,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2285127892079670)]),((768,27204,2,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-768748603721455)]),((768,27204,4,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-900095186133790)]),((768,27206,2,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3720421490442946,-2152720621883098)]),((768,27206,5,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2454625367655386)]),((768,27206,6,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-933353368661996)]),((768,27206,8,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-1066113000493414)]),((768,27211,1,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-7534522176590841,-6996342021120067),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-705895646745932)]),((768,27211,2,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-7534522176590841,-6996342021120067),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-769685352443948)]),((768,27214,4,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-514802510237049)]),((768,27214,5,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-622305234782233)]),((768,27215,5,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-443749399060010)]),((768,27215,7,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-551252123605194)]),((768,27223,0,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-17338067057741901),(-7534522176590841,-6996342021120067),(-17338067057741901,-16998104958570491),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-390060006318290)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27201S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27201S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27201S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27201S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27201S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27201S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27204S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27204S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27204S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27204S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27204S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27204S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27204S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27204S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27204S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27206S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27206S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27206S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27206S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27206S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27206S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27206S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27206S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27206S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27206S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27206S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27206S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27211S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27211S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27211S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27211S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27211S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27211S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27214S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27214S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27214S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27214S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27214S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27214S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27215S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27215S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27215S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27215S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27215S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27215S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27223S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27223S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27223S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0088
