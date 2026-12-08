import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0112
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0112
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27514,1,0),[(73100456770960552,74279496396298625),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-9149062643003164,-8879972565267777),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1344529132337160)]),((768,27514,2,0),[(73100456770960552,74279496396298625),(345311230270888240,345532300200639129),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-8879972565267777,-8610882487532389),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1108634186735196)]),((768,27514,3,0),[(73100456770960552,74279496396298625),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-8879972565267777,-8610882487532389),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1407152946163643)]),((768,27514,4,0),[(73100456770960552,74279496396298625),(345311230270888240,345532300200639129),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-8879972565267777,-8610882487532389),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1408633729721122)]),((768,27514,5,0),[(73100456770960552,74279496396298625),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-9040128134064445,-8879972565267777),(-12069962613614816,-11558711371827934),(-10225422953944712,-9999405663333465),(-3397667600411723,-2719696793371279),(-2152720621883098,-1788273487365588)]),((768,27516,1,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3043295558692597,-2152720621883098)]),((768,27522,0,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-8879972565267777,-8610882487532389),(-12092433774315544,-10878787173485114),(-9687242798473938,-9418152720738551),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,27522,1,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12091557553972043,-10878787173485114),(-9687242798473938,-9052904666063309),(-1359848396685640,-21906949739410),(-2979603851322472,-2152720621883098)]),((768,27522,2,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8889340412780676),(-2719696793371279,-1359848396685640),(-2152720621883098,-409149504130818)]),((768,27523,1,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-3411197134268283)]),((768,27532,0,0),[(70152857707615368,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8788244328921403),(-5439393586742557,-2719696793371279),(-2152720621883098,-132322962811548)]),((768,27532,14,0),[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-308150698023496)]),((768,27533,0,0),[(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(0,3537118876014220),(-15978218661056262,-15638256561884852),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9076869580688443),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27533,1,0),[(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(0,3537118876014220),(-16318180760227671,-15978218661056262),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9009550494034449),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27533,2,0),[(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(0,3537118876014220),(-15978218661056262,-15638256561884852),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8941211071848878),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27533,3,0),[(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(0,3537118876014220),(-16318180760227671,-15978218661056262),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8826609953715017),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27514S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27514S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27514S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27514S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27514S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27514S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27514S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27514S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27514S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27514S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27514S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27514S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27514S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27514S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27514S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27516S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27516S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27516S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27522S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27522S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27522S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27522S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27522S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27522S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27522S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27522S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27522S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27523S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27523S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27523S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27532S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27532S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27532S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27532S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27532S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27532S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27533S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27533S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27533S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27533S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27533S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27533S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27533S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27533S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27533S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27533S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27533S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27533S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0112
