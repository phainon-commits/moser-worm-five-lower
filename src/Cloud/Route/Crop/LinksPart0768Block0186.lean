import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0186
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0186
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,28900,1,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16312994775184761,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3739619795222471,-2152720621883098)]),((768,28900,2,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16190939298947676,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-1002478939198520)]),((768,28900,5,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2759947084536954)]),((768,28900,10,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2897615279674236)]),((768,28900,11,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2923545925464725)]),((768,28900,16,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2687656023894343)]),((768,28900,17,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2687672597140972)]),((768,28904,0,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8879972565267777),(-14958332363542032,-13598483966856393),(-10898148148283180,-10763603109415486),(-2719696793371279,-1359848396685640),(-3597569777791742,-2152720621883098)]),((768,28904,1,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-15546387002582172,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-1295469440012377)]),((768,28904,6,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5343164272784606,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,28904,7,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-15478902904037832,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3473949931188093)]),((768,28904,12,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-3045935028362205)]),((768,28904,13,0),[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-3045932866634384)]),((768,28906,2,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3746113625597169,-2152720621883098)]),((768,28906,5,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2830222694274324)]),((768,28906,6,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2801878839659505)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L28900S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28900S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28900S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L28900S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28900S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28900S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L28900S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28900S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28900S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L28900S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28900S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28900S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L28900S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28900S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28900S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L28900S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28900S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28900S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L28900S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28900S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28900S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L28904S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28904S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28904S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L28904S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28904S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28904S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L28904S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28904S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28904S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L28904S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28904S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28904S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L28904S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28904S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28904S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L28904S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28904S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28904S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L28906S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28906S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28906S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L28906S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28906S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28906S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L28906S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28906S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28906S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0186
