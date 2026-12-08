import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0188
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0188
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,28919,4,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3528019067450394,-2152720621883098)]),((768,28919,11,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3306811621241179)]),((768,28919,12,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3044148000030065)]),((768,28920,0,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9149062643003164,-8879972565267777),(-13598483966856393,-12238635570170754),(-10898148148283180,-10763603109415486),(-2719696793371279,-1359848396685640),(-3869321302762920,-2152720621883098)]),((768,28920,2,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-3122102787564057)]),((768,28920,3,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2736379207254969)]),((768,28921,0,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9149062643003164,-8879972565267777),(-13598483966856393,-12238635570170754),(-10898148148283180,-10763603109415486),(-2719696793371279,-1359848396685640),(-4029328072627901,-2152720621883098)]),((768,28921,5,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2942247753421329)]),((768,28921,6,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2635218992137002)]),((768,28930,5,0),[(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-359839051378783)]),((768,28934,1,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2458176365889575)]),((768,28934,2,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2153642238510842)]),((768,28934,3,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2167110523412471)]),((768,28938,0,0),[(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2850790093340570)]),((768,28938,1,0),[(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2878566854690310)]),((768,28938,2,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2589832075380333)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L28919S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28919S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28919S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L28919S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28919S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28919S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L28919S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28919S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28919S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L28920S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28920S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28920S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L28920S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28920S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28920S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L28920S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28920S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28920S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L28921S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28921S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28921S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L28921S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28921S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28921S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L28921S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28921S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28921S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L28930S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28930S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28930S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L28934S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28934S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28934S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L28934S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28934S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28934S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L28934S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28934S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28934S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L28938S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28938S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28938S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L28938S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28938S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28938S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L28938S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28938S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28938S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0188
