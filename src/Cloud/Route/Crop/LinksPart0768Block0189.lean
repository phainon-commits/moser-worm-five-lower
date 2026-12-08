import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0189
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0189
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,28946,2,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-15638256561884852),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4101967171449715,-2152720621883098)]),((768,28946,6,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-15638256561884852),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3178796981977158)]),((768,28959,0,0),[(74869016208967662,75458536021636699),(350174768725407793,350616908584909570),(7074237752028440,8842797190035550),(-14958332363542032,-14278408165199213),(-9687242798473938,-9418152720738551),(-15298294462713442,-14958332363542032),(-11839963420357035,-11301783264886261),(-3399620991714099,-2719696793371279),(-3229080932824647,-2210446681042821)]),((768,28965,5,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4072267192915102,-2152720621883098)]),((768,28965,12,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3178847422292984)]),((768,28965,13,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3162304439853757)]),((768,28965,14,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3195170629070396)]),((768,28965,15,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3176381611425007)]),((768,28970,11,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3178872642450898)]),((768,28970,12,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3162330380587611)]),((768,28970,13,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3195196569804250)]),((768,28970,14,0),[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3176407552158860)]),((768,28974,1,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-6407044208438786,-4305441243766195)]),((768,28974,4,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-1011282215462134)]),((768,28974,6,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-16318180760227671,-13652082206741653),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-907563235179881)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L28946S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28946S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28946S1O0.localLedger at h
  simp at h
theorem linksP768L28946S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28946S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28946S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L28946S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28946S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28946S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L28959S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28959S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28959S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L28965S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28965S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28965S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L28965S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28965S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28965S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L28965S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28965S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28965S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L28965S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28965S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28965S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L28965S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28965S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28965S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L28970S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28970S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28970S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L28970S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28970S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28970S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L28970S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28970S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28970S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L28970S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28970S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28970S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L28974S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28974S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28974S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L28974S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28974S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28974S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L28974S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28974S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28974S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0189
