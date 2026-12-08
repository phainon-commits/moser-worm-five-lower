import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0173
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0173
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,28548,1,0),[(71331897332953441,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9687242798473938,-9418152720738551),(-13598483966856393,-12238635570170754),(-11032693187150874,-10763603109415486),(-2719696793371279,-1359848396685640),(-3812758253170968,-2152720621883098)]),((768,28550,1,0),[(70742377520284405,71921417145622478),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3364245126569111,-2152720621883098)]),((768,28558,0,0),[(71331897332953441,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9687242798473938,-9418152720738551),(-13402648359795903,-12238635570170754),(-11032693187150874,-10763603109415486),(-2719696793371279,-1359848396685640),(-3605192030089074,-2152720621883098)]),((768,28560,0,0),[(71331897332953441,71921417145622478),(347521929568397128,347964069427898905),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9687242798473938,-9418152720738551),(-13352721814614844,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,28560,2,0),[(70742377520284405,71921417145622478),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3975669664651617,-2152720621883098)]),((768,28569,0,0),[(72510936958291515,73100456770960552),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-16138056230683241,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]),((768,28569,3,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-11099036974269563),(-9687242798473938,-9149062643003164),(-16248302187833449,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-1002532982394049)]),((768,28569,5,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-11099096782072614),(-9687242798473938,-9149062643003164),(-16248233012543173,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,-955815882451439)]),((768,28569,10,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2842878890091145)]),((768,28572,0,0),[(73689976583629588,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9418152720738551),(-16318180760227671,-14958332363542032),(-11570873342621648,-11301783264886261),(-2719696793371279,-1359848396685640),(-3745640207204340,-2152720621883098)]),((768,28575,3,0),[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3248262664357542)]),((768,28591,0,0),[(73689976583629588,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9418152720738551),(-16318180760227671,-14958332363542032),(-11570873342621648,-11301783264886261),(-4079545190056918,-2719696793371279),(-4141582995499887,-2241246258462453)]),((768,28591,3,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16267546609473159,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-3699832474098489,-2152720621883098)]),((768,28604,1,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4297187766945090,-2152720621883098)]),((768,28604,2,0),[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-15881126952805665,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-3494897073774920,-2152720621883098)]),((768,28613,0,0),[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(-14278408165199213,-13598483966856393),(-9687242798473938,-9552697759606245),(-13598483966856393,-12918559768513574),(-11570873342621648,-11301783264886261),(-3399620991714099,-2719696793371279),(-3229080932824647,-2183440935949286)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L28548S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28548S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28548S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L28550S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28550S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28550S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L28558S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28558S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28558S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L28560S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28560S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28560S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L28560S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28560S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28560S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L28569S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28569S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28569S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L28569S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28569S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28569S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L28569S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28569S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28569S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L28569S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28569S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28569S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L28572S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28572S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28572S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L28575S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28575S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28575S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L28591S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28591S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28591S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L28591S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28591S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28591S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L28604S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28604S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28604S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L28604S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28604S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28604S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L28613S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L28613S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L28613S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0173
