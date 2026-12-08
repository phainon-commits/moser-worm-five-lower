import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0023
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,13338,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-11855116411807270,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-1954054952816768)]),((784,13338,4,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-310732521617875)]),((784,13338,5,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-12515248280579715,-9246203485525693),(2719696793371278,4079545190056917),(-4305441243766195,-1918131359885099)]),((784,13536,2,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-13634358200336145,-8610882487532389),(-10878787173485114,-5439393586742557),(-14501308334364369,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]),((784,13536,3,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-16069726896560835,-8610882487532389),(-5439393586742557,0),(-15908382737750511,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]),((784,13536,4,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-21310828793150120,-16318180760227671),(-10726755738128251,-8610882487532389),(-5439393586742557,0),(-11537258835290924,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1939161368705068)]),((784,13536,5,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-16061626181839091,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-297867358778344)]),((784,13536,6,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-13745770769933827,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]),((784,13644,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-2719696793371279,0),(-8591653197987427,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-5661455636017060),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,13644,3,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-5587658571659056),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,13974,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-13454503886769358,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-7725389052254444,-4305441243766195)]),((784,13974,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-13992684042240132,-13454503886769358),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-7806737031891682,-4305441243766195)]),((784,13974,2,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-14192666924125474,-10878787173485114),(-14270517948724051,-13992684042240132),(-15583932611955635,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6523984316075118,-4305441243766195)]),((784,13974,3,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-14631412643855490,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]),((784,13974,6,0),[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-14471240862100163,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L13338S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13338S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13338S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L13338S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13338S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13338S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L13338S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13338S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13338S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L13536S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13536S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13536S0O0.localLedger at h
  simp at h
theorem linksP784L13536S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13536S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13536S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L13536S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13536S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13536S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L13536S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13536S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13536S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L13536S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13536S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13536S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L13536S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13536S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13536S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L13644S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13644S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13644S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L13644S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13644S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13644S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L13974S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13974S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13974S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L13974S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13974S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13974S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L13974S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13974S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13974S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L13974S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13974S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13974S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L13974S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L13974S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L13974S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0023
