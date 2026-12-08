import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0010
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,5422,0,0),[(69563337894946331,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8161092500364179,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,0)]),((784,5422,1,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-7365939111883466,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((784,5430,0,0),[(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8469506208605915,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,0)]),((784,5430,1,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8468214936520755,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((784,5430,4,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-2631036048803102,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-620861200597713),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((784,5430,5,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5969421146023880,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-5694059535591401),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((784,5846,0,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11360485704445199,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6996342021120067,-6458161865649292)]),((784,5846,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11793539594822159,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-6458161865649292)]),((784,5846,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11793539594822159,-8610882487532389),(-16318180760227671,-10878787173485114),(-16312579723443102,-12916323731298583),(0,2719696793371278),(-8610882487532389,-6458161865649292)]),((784,5846,3,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11793539594822159,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-6458161865649292)]),((784,5846,4,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11793539594822159,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-6458161865649292)]),((784,5867,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11760139458833699,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6996342021120067,-6458161865649292)]),((784,5867,1,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11793539594822159,-8610882487532389),(-10878787173485114,-5439393586742557),(-17035967351141742,-12916323731298583),(0,2719696793371278),(-8610882487532389,-6458161865649292)]),((784,5867,2,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11793539594822159,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-6458161865649292)]),((784,7419,0,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(2652839157010665,3537118876014220),(-13598483966856393,-12238635570170754),(-8571639201243393,-5471583875727120),(-8159090380113836,-5439393586742557),(-11950138761065086,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((784,7419,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8193123542065919,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L5422S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5422S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5422S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L5422S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5422S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5422S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L5430S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5430S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5430S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L5430S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5430S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5430S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L5430S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5430S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5430S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L5430S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5430S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5430S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L5846S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5846S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5846S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L5846S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5846S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5846S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L5846S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5846S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5846S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L5846S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5846S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5846S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L5846S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5846S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5846S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L5867S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5867S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5867S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L5867S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5867S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5867S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L5867S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5867S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5867S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L7419S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L7419S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L7419S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L7419S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L7419S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L7419S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0010
