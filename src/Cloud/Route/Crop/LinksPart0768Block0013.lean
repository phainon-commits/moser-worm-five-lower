import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0013
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,11697,1,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(-12654244497175116,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,11697,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(-12668387961732881,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9257694510046921),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,11839,4,0),[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-8610882487532389,-4869693998487711),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]),((768,11955,0,0),[(70742377520284405,75458536021636699),(339563412097365133,341331971535372243),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8591880179408647,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((768,11955,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-1077551422970995),(-2719696793371279,0),(-2152720621883098,0)]),((768,11961,1,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8600885937511507,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]),((768,11962,0,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-4305441243766195,-601416458846579),(-5439393586742557,0),(-2152720621883098,0)]),((768,11962,1,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]),((768,11962,5,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,-1916518710930530),(-5439393586742557,0),(-2152720621883098,0)]),((768,11962,6,0),[(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-53821978714749),(-16318180760227671,-10878787173485114),(-10421367728260168,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]),((768,11978,0,0),[(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(14148475504056880,15917034942063990),(-27196967933712784,-21757574346970227),(-13203385333275000,-8610882487532389),(-21757574346970227,-11127725264183883),(-19372078873307007,-17221764975064777),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((768,11978,2,0),[(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(-32636361520455340,-21757574346970227),(-13825220031968166,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L11697S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11697S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11697S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L11697S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11697S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11697S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L11839S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11839S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11839S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L11955S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11955S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11955S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L11955S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11955S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11955S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L11961S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11961S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11961S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L11962S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11962S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11962S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L11962S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11962S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11962S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L11962S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11962S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11962S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L11962S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11962S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11962S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L11978S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11978S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11978S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L11978S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11978S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11978S1O0.localLedger at h
  simp at h
theorem linksP768L11978S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11978S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11978S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L11978S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11978S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11978S3O0.localLedger at h
  simp at h
theorem linksP768L11978S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11978S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11978S4O0.localLedger at h
  simp at h
theorem linksP768L11978S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11978S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11978S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0013
