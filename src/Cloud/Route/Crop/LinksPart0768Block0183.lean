import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0183
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0183
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,28880,10,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3389040144677561)]),((768,28880,11,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3094423303966267)]),((768,28881,12,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3125444098199595)]),((768,28881,13,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3125443377623655)]),((768,28883,3,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4204149163251139,-2152720621883098)]),((768,28883,6,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2898121123984383)]),((768,28883,7,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2858854058689354)]),((768,28883,8,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3084205537131689)]),((768,28883,9,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2858852617537473)]),((768,28885,0,0),[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8879972565267777),(-16318180760227671,-14958332363542032),(-10898148148283180,-10763603109415486),(-4079545190056918,-2719696793371279),(-4054948150188086,-2152720621883098)]),((768,28885,2,0),[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-1320714097507625)]),((768,28885,3,0),[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-859918754002003)]),((768,28885,5,0),[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16117717254190095,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3597260650713320,-2152720621883098)]),((768,28885,10,0),[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5409499052704042,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,28885,12,0),[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-3130467953655920)]),((768,28885,15,0),[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2642800171605733)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L28880S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28880S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28880S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L28880S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28880S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28880S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L28881S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28881S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28881S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L28881S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28881S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28881S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L28883S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28883S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28883S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L28883S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28883S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28883S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L28883S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28883S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28883S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L28883S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28883S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28883S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L28883S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28883S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28883S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L28885S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28885S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28885S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L28885S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28885S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28885S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L28885S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28885S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28885S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L28885S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28885S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28885S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L28885S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28885S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28885S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L28885S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28885S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28885S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L28885S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28885S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28885S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0183
