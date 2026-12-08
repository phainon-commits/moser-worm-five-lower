import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0136
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0136
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27590,5,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9944480482853995),(-1359848396685640,0),(-2152720621883098,-1300855024590772)]),((768,27591,0,0),[(73100456770960552,75458536021636699),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(-12918559768513574,-12238635570170754),(-9418152720738551,-9149062643003164),(-14942235237465913,-13598483966856393),(-10763603109415486,-10111310386298427),(-2719696793371279,-1359848396685640),(-3502111480089997,-2152720621883098)]),((768,27591,1,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9609556785765707,-9149062643003164),(-14884358577934650,-13598483966856393),(-10763603109415486,-10130863214440619),(-2719696793371279,-1359848396685640),(-2152720621883098,-1549801762200827)]),((768,27591,2,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8756961965621718),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27591,4,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9766797264595570),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27591,5,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9070417543718287),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27591,6,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9486766322069435,-9149062643003164),(-12027779377489073,-10878787173485114),(-10063612582500962,-9302566215006220),(-5439393586742557,-4079545190056918),(-2152720621883098,-1681924404900950)]),((768,27591,7,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10491893377848850,-8952511864321846),(-4079545190056918,-2719696793371279),(-2152720621883098,-1369012861639367)]),((768,27591,8,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9806125578845531),(-5439393586742557,-4079545190056918),(-2152720621883098,-1127312235685767)]),((768,27591,9,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9303394877337656),(-4079545190056918,-2719696793371279),(-2152720621883098,-656502327760753)]),((768,27591,10,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8701917890112085),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27591,11,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9003444333515675),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27591,12,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9329112232649792),(-1359848396685640,0),(-4004509275513417,-2152720621883098)]),((768,27591,14,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9205748911080919),(-2719696793371279,-1359848396685640),(-2152720621883098,-592018707432152)]),((768,27591,15,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9100840980497040),(-1359848396685640,0),(-2152720621883098,-521009551387476)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27590S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27590S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27590S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27591S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27591S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27591S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27591S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27591S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27591S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27591S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27591S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27591S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27591S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27591S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27591S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27591S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27591S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27591S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27591S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27593S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27593S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27593S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0136
