import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0135
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0135
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27584,26,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9132639276170038),(-1359848396685640,0),(-2152720621883098,-554684226809221)]),((768,27586,0,0),[(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9418152720738551,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10246882426025146),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)]),((768,27586,5,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9459472346599749,-9149062643003164),(-13056406576412076,-12238635570170754),(-10677811337953929,-10225422953944712),(-3913997011066436,-2719696793371279),(-2152720621883098,-1788789419738899)]),((768,27586,10,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9455305976512476,-9149062643003164),(-13047898015708078,-12238635570170754),(-10670795090022456,-10225422953944712),(-2719696793371279,-1635322597108801),(-2152720621883098,-1786748748675745)]),((768,27587,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4142473627362196,-3229080932824647)]),((768,27588,1,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3769001279191436,-2152720621883098)]),((768,27588,2,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13517298477093710,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,-48971782060056),(-2943216207485200,-2152720621883098)]),((768,27588,4,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3774164205804254,-2152720621883098)]),((768,27588,5,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-835651197481909)]),((768,27588,6,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-812439284714472)]),((768,27588,7,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-212227628840207)]),((768,27588,8,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-171151197358886)]),((768,27590,1,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8777262751590023),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,27590,4,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9865006000661743),(-2719696793371279,-1359848396685640),(-2152720621883098,-1238433692603536)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27584S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27584S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27584S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27586S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27586S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27586S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27586S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27586S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27586S1O0.localLedger at h
  simp at h
theorem linksP768L27586S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27586S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27586S2O0.localLedger at h
  simp at h
theorem linksP768L27586S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27586S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27586S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27586S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27586S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27586S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27587S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27587S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27587S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27588S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27588S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27588S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27588S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27588S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27588S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27588S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27588S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27588S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27588S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27588S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27588S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27588S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27588S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27588S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27588S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27588S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27588S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27588S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27588S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27588S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27590S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27590S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27590S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27590S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27590S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27590S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0135
