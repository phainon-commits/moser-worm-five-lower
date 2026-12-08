import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0012
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,10541,3,0),[(61310060517579817,66026219018932111),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-1597624225635978),(-16318180760227671,-10878787173485114),(-11994455622550292,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,10541,5,0),[(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-3863059497841024,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4506054629599368),(-2719696793371279,0),(-2152720621883098,0)]),((768,10687,3,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-12916323731298583,-10053342934198675),(-16318180760227671,-12473003074923098),(-14843665492853611,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,10687,4,0),[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-12916323731298583,-8718243258617318),(-16318180760227671,-10878787173485114),(-16454717651138557,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,10687,5,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-9807539348840556,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-6908508858019414),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,10921,1,0),[(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-14628863246178428,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((768,10921,4,0),[(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-2288142061238276),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((768,10921,5,0),[(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-2736487293646026),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((768,10921,6,0),[(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-14469760078542683,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((768,10921,7,0),[(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-14793315249019608,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((768,11065,0,0),[(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5714256558624292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,11264,0,0),[(70742377520284405,75458536021636699),(364323244229464673,367860363105478894),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8868427137263048),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,11264,1,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-16951918652879962,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,11327,3,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4870936271408925),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,11513,0,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-4305441243766195,-601416458846579),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L10541S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10541S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10541S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L10541S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10541S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10541S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L10687S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10687S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10687S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L10687S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10687S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10687S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L10687S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10687S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10687S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L10921S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10921S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10921S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L10921S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10921S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10921S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L10921S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10921S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10921S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L10921S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10921S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10921S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L10921S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10921S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10921S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L10921S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10921S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10921S8O0.localLedger at h
  simp at h
theorem linksP768L11065S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11065S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11065S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L11264S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11264S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11264S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L11264S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11264S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11264S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L11327S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11327S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11327S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L11513S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L11513S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L11513S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0012
