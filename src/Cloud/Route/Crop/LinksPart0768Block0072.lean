import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0072
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0072
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,26548,2,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-9687242798473938,-8849767823286927),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,26548,6,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-9687242798473938,-8705617326989992),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,26548,7,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-9687242798473938,-8788236402586059),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,26551,6,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2264350805414774)]),((768,26551,7,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2423411459070036)]),((768,26559,1,0),[(68384298269608258,69563337894946331),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8839998254687264),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]),((768,26559,2,0),[(68384298269608258,69563337894946331),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8699599076735944),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,26559,5,0),[(68384298269608258,69563337894946331),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8973407846016905),(-5439393586742557,-4079545190056918),(-4305441243766195,-3451164599377360)]),((768,26559,7,0),[(68384298269608258,69563337894946331),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8860687431087434),(-4079545190056918,-2719696793371279),(-2152720621883098,-1390630139850746)]),((768,26560,0,0),[(69563337894946331,70742377520284405),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-8879972565267777,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-9028320776705389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,26562,1,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4286879928117965,-2152720621883098)]),((768,26563,7,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2526165588168122)]),((768,26570,1,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-17678029156913310,-16318180760227671),(-12877460909106107,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2345116559692185)]),((768,26570,5,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-17678029156913310,-16318180760227671),(-10763603109415486,-8769138257862247),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,26570,6,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-17678029156913310,-16318180760227671),(-10763603109415486,-9105867718257126),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,26570,9,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2628222920331860)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L26548S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26548S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26548S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L26548S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26548S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26548S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L26548S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26548S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26548S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L26551S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26551S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26551S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L26551S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26551S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26551S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L26559S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26559S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26559S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L26559S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26559S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26559S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L26559S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26559S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26559S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L26559S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26559S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26559S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L26560S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26560S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26560S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L26562S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26562S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26562S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L26563S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26563S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26563S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L26570S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26570S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26570S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L26570S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26570S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26570S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L26570S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26570S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26570S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L26570S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26570S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26570S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0072
