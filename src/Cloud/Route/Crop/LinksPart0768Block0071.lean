import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0071
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0071
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,26510,6,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-843914041790239)]),((768,26510,7,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-1229786060743045)]),((768,26510,8,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4210893754053089,-2152720621883098)]),((768,26510,11,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2641272550612129)]),((768,26512,2,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-2152720621883098,-1142240407442604)]),((768,26523,3,0),[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3232549064825691)]),((768,26532,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-17806495777435933),(-13347844956650357,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5138892522902127,-2719696793371279),(-6902040968378570,-4305441243766195)]),((768,26532,2,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-7212772769420506,-4305441243766195)]),((768,26532,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-17371783841820160),(-13500184077933761,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-6323362283330659,-4305441243766195)]),((768,26532,6,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13983836090268214,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26532,8,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13983823840477228,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,26532,9,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-13705577043979471,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((768,26546,3,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-9687242798473938,-9149062643003164),(-17678029156913310,-16318180760227671),(-9687242798473938,-8983254516242188),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,26546,5,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-9687242798473938,-9149062643003164),(-17678029156913310,-16318180760227671),(-9687242798473938,-8849445725841577),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,26547,0,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-19122868078391802,-19037877553598949),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8977577818983880),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,26547,1,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-19207858603184654,-19122868078391802),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8952399454475147),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L26510S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26510S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26510S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L26510S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26510S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26510S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L26510S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26510S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26510S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L26510S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26510S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26510S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L26512S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26512S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26512S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L26523S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26523S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26523S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L26532S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26532S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26532S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L26532S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26532S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26532S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L26532S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26532S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26532S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L26532S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26532S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26532S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L26532S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26532S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26532S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L26532S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26532S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26532S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L26546S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26546S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26546S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L26546S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26546S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26546S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L26547S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26547S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26547S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L26547S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26547S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26547S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0071
