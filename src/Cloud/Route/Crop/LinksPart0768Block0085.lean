import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0085
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0085
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27164,1,0),[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2415010984757095)]),((768,27164,3,0),[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2449578453768969)]),((768,27167,1,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7745947083833464),(-16998104958570491,-16318180760227671),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,27170,1,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-16998104958570491,-16658142859399081),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1478678755157571)]),((768,27170,2,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-16998104958570491,-16658142859399081),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1155669781243453)]),((768,27170,3,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-16998104958570491,-16658142859399081),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1370701891643616)]),((768,27196,0,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8559028401710815,-7534522176590841),(-16998104958570491,-16318180760227671),(-9283607681870858,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,27196,5,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-656343080477930)]),((768,27196,6,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-702688363235304)]),((768,27196,9,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4099213850781526,-2152720621883098)]),((768,27196,13,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2407457187174099)]),((768,27197,2,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-6333064117791926,-4305441243766195)]),((768,27197,5,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-579915193361601)]),((768,27197,13,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2172257597354600)]),((768,27197,14,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2571791015561057)]),((768,27197,15,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-638732925071000)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27164S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27164S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27164S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27164S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27164S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27164S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27167S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27167S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27167S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27170S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27170S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27170S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27170S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27170S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27170S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27170S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27170S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27170S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27196S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27196S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27196S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27196S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27196S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27196S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27196S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27196S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27196S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27196S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27196S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27196S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27196S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27196S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27196S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27197S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27197S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27197S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27197S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27197S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27197S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27197S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27197S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27197S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27197S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27197S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27197S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27197S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27197S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27197S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0085
