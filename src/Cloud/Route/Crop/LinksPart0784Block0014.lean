import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0014
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,10793,8,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2254959539183811)]),((784,10793,9,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2206054050110269)]),((784,10794,7,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2259491241272856)]),((784,10801,23,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2219941710209199)]),((784,10810,12,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2295464553944411)]),((784,10812,11,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-301408268949368),(-10631966855475118,-9687242798473938),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2856872474853311)]),((784,10823,0,0),[(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-9956332876209325,-9687242798473938),(-5439393586742557,-4079545190056918),(-10763603109415486,-9067808338238173),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,10823,1,0),[(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9956332876209325,-9687242798473938),(-5439393586742557,-4079545190056918),(-10763603109415486,-8614575439226832),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,10823,24,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-10763603109415486,-9306615131215211),(0,2719696793371278),(-4305441243766195,-2497982421988007)]),((784,10825,2,0),[(66026219018932111,68384298269608258),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3936059605208968,-2152720621883098)]),((784,10825,3,0),[(66026219018932111,68384298269608258),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4007960113691894,-2152720621883098)]),((784,10825,5,0),[(66026219018932111,68384298269608258),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3959231165723745,-2152720621883098)]),((784,10829,7,0),[(68384298269608258,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10763603109415486,-9244173623101644),(2719696793371278,4079545190056917),(-4164719247793585,-2152720621883098)]),((784,10829,9,0),[(68384298269608258,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10763603109415486,-9359380745601364),(4079545190056917,5439393586742556),(-4070553663328880,-2152720621883098)]),((784,10833,2,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10763603109415486,-8796453130034204),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,10833,5,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10763603109415486,-8659679169638932),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L10793S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10793S8O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10793S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L10793S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10793S9O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10793S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L10794S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10794S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10794S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L10801S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10801S23O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10801S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L10810S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10810S12O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10810S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L10812S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10812S11O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10812S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L10823S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10823S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10823S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L10823S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10823S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10823S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L10823S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10823S24O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10823S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L10825S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10825S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10825S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L10825S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10825S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10825S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L10825S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10825S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10825S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L10829S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10829S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10829S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L10829S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10829S9O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10829S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L10833S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10833S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10833S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L10833S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10833S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10833S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0014
