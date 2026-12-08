import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0110
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0110
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27505,3,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4137678194478972,-2152720621883098)]),((768,27505,4,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-3307246128533229,-2152720621883098)]),((768,27505,6,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4096575101687857,-2152720621883098)]),((768,27505,7,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-999050438874196)]),((768,27505,8,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-495993316465328)]),((768,27507,0,0),[(73100456770960552,74279496396298625),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-11558711371827934,-11218749272656524),(-8879972565267777,-8610882487532389),(-12918559768513574,-12238635570170754),(-10225422953944712,-9873430253980717),(-3941098592760041,-2719696793371279),(-2152720621883098,-1673428814563879)]),((768,27507,1,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13519402558839617,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1397606756105498),(-2958049983793847,-2152720621883098)]),((768,27507,3,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11558711371827934,-11218749272656524),(-9099290301073345,-8610882487532389),(-13441888043205197,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1546134030664296)]),((768,27507,4,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1384952722016497)]),((768,27508,1,0),[(73100456770960552,74279496396298625),(345311230270888240,345532300200639129),(3537118876014220,5305678314021330),(-11558711371827934,-11218749272656524),(-8879972565267777,-8610882487532389),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1078435569649840)]),((768,27508,2,0),[(73100456770960552,74279496396298625),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-11558711371827934,-11218749272656524),(-8879972565267777,-8610882487532389),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1300025641683396)]),((768,27508,3,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1379227746170184),(-3044411730824244,-2152720621883098)]),((768,27508,6,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12161843251772578,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,-36023032411440),(-2959334050119603,-2152720621883098)]),((768,27509,1,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11558711371827934,-11238535432295408),(-8722348379749660,-8610882487532389),(-11323686611745969,-10904020301765314),(-9684599725924626,-9504973834930938),(-4637095687812983,-4079545190056918),(-2152720621883098,-1849972802260564)]),((768,27509,2,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9019766099141206),(-4079545190056918,-2719696793371279),(-2152720621883098,-1430313698039313)]),((768,27509,3,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8747881988196998),(-4079545190056918,-2719696793371279),(-2152720621883098,-99082794681852)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27505S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27505S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27505S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27505S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27505S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27505S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27505S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27505S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27505S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27505S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27505S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27505S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27505S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27505S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27505S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27507S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27507S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27507S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27507S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27507S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27507S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27507S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27507S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27507S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27507S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27507S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27507S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27508S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27508S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27508S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27508S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27508S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27508S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27508S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27508S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27508S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27508S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27508S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27508S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27509S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27509S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27509S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27509S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27509S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27509S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27509S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27509S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27509S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0110
