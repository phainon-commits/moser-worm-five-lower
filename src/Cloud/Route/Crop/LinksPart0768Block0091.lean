import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0091
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0091
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27318,2,0),[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10692111167490756,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]),((768,27320,1,0),[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-16318180760227671,-15978218661056262),(-10689660488717526,-9687242798473938),(-16488161809813376,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27320,2,0),[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10692111167490756,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27320,3,0),[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10389829560501648,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4116667641209393,-2152720621883098)]),((768,27320,4,0),[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10208228570855381,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27320,5,0),[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10692111167490756,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27320,6,0),[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10692111167490756,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27320,7,0),[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10538351070452923,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27322,0,0),[(73100456770960552,74279496396298625),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-15978218661056262),(-10291407533957123,-8610882487532389),(-16658142859399081,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27322,1,0),[(73100456770960552,74279496396298625),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-15978218661056262),(-9696859604974239,-8610882487532389),(-16658142859399081,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27322,2,0),[(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9384760150797464,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,-1364872432285948)]),((768,27322,3,0),[(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10485972405346753,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,27322,4,0),[(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10485994743200905,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27322,5,0),[(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10485972405346753,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,27322,6,0),[(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10374320604536865,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,27339,1,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10009059939782668,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-702476513908832)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27318S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27318S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27318S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27320S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27320S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27320S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27320S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27320S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27320S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27320S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27320S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27320S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27320S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27320S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27320S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27320S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27320S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27320S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27320S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27320S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27320S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27320S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27320S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27320S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27322S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27322S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27322S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27322S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27322S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27322S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27322S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27322S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27322S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27322S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27322S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27322S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27322S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27322S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27322S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27322S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27322S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27322S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27322S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27322S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27322S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27339S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27339S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27339S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0091
