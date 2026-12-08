import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0094
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0094
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27441,0,0),[(74279496396298625,75458536021636699),(346195509989891795,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10898148148283180,-10763603109415486),(-2719696793371279,-1359848396685640),(-6119558907809426,-4305441243766195)]),((768,27441,1,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-6064527802666720,-4305441243766195)]),((768,27443,3,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16015274413898254,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3571621838178685,-2152720621883098)]),((768,27443,4,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-15354976812659522,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-1357445456068459)]),((768,27443,6,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5144443119370868,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27443,10,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16297635699015576,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3076981763329387)]),((768,27443,11,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16246185856296555,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3100291674424716)]),((768,27443,12,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2954457192155115)]),((768,27443,13,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2942307561224380)]),((768,27444,2,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-15878500453502982,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3502315403081125,-2152720621883098)]),((768,27444,6,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-4804448729390130,-2719696793371279),(-4305441243766195,-2242088611736756)]),((768,27444,10,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16090373558980523,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3158403962288484)]),((768,27444,11,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16038981362336732,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3182438052203894)]),((768,27445,5,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4181422198091577,-2152720621883098)]),((768,27445,10,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2777900954667444)]),((768,27445,11,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2792243298184753)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27441S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27441S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27441S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27441S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27441S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27441S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27443S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27443S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27443S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27443S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27443S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27443S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27443S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27443S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27443S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27443S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27443S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27443S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27443S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27443S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27443S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27443S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27443S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27443S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27443S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27443S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27443S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27444S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27444S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27444S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27444S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27444S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27444S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27444S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27444S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27444S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27444S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27444S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27444S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27445S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27445S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27445S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27445S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27445S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27445S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27445S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27445S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27445S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0094
