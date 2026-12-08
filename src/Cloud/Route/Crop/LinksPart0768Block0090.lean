import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0090
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0090
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27231,4,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-6996342021120067,-6458161865649292),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-401647588015529)]),((768,27231,5,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-6996342021120067,-6458161865649292),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-532728998481805)]),((768,27259,3,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15822393528481289),(-10937627243048665,-10763603109415486),(-16833492717654568,-16318180760227671),(-12772531361244017,-11839963420357035),(-3884134182369297,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27283,0,0),[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-10622546045630600,-8610882487532389),(-16658142859399081,-16318180760227671),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]),((768,27283,1,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(-15638256561884852,-14958332363542032),(-10758502872909481,-8610882487532389),(-16998104958570491,-16318180760227671),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27283,2,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(-15638256561884852,-14958332363542032),(-10758479814479389,-8610882487532389),(-16998104958570491,-16318180760227671),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,27283,3,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(-10758499270029780,-8610882487532389),(-16998104958570491,-16318180760227671),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27283,4,0),[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(-10758479814479389,-8610882487532389),(-16998104958570491,-16318180760227671),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,27305,0,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-15978218661056262),(-10528930981184345,-9687242798473938),(-16488161809813376,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2799384205753912)]),((768,27306,0,0),[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15978218661056262),(-10067350930479650,-9687242798473938),(-16488161809813376,-16318180760227671),(-11839963420357035,-11418082059935654),(-5360098527959460,-4079545190056918),(-4304068546599772,-3039205569655003)]),((768,27306,1,0),[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10443059946369346,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27306,2,0),[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10443059946369346,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27306,4,0),[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10443059946369346,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27306,5,0),[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10443059946369346,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27318,1,0),[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-10689660488717526,-9687242798473938),(-16488161809813376,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-6314299599728509,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27231S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27231S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27231S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27231S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27231S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27231S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27259S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27259S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27259S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27283S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27283S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27283S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27283S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27283S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27283S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27283S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27283S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27283S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27283S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27283S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27283S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27283S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27283S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27283S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27305S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27305S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27305S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27306S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27306S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27306S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27306S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27306S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27306S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27306S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27306S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27306S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27306S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27306S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27306S3O0.localLedger at h
  simp at h
theorem linksP768L27306S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27306S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27306S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27306S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27306S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27306S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27318S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27318S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27318S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0090
