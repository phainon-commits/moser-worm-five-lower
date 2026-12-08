import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0005
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,315,0,0),[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8879972565267777,-8610882487532389),(5269412537156851,5439393586742556),(-11881321597031044,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,315,1,0),[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8879972565267777,-8610882487532389),(5099431487571146,5269412537156851),(-11876704146405093,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,326,6,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11481507154207839,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,326,14,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11481507154207839,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,345,1,0),[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,18765887878279475),(-8610882487532389,-7534522176590841),(2832431980107527,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-368233040508261)]),((113,345,2,0),[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,18765887878279475),(-8610882487532389,-7534522176590841),(2832431980107527,5439393586742556),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-3702778909118700,-354769799638215)]),((113,345,3,0),[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,18765887878279475),(-8610882487532389,-7534522176590841),(2832431980107527,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-659051725437815)]),((113,361,1,0),[(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12223879796207651,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,368,2,0),[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,5108446027693281),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((113,371,8,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(11142964724746964,13598483966856391),(-8610882487532389,-7658803511907756),(2719696793371278,5228971721208940),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-287282818790112)]),((113,371,9,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16086602785084518),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4123176603678839,-2152720621883098)]),((113,373,2,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-3787294540589845,0)]),((113,378,0,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5099431487571146,5439393586742556),(-11570873342621648,-11301783264886261),(1359848396685639,2719696793371278),(-4280669284087836,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L315S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L315S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L315S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L315S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L315S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L315S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L326S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L326S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L326S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L326S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L326S14O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L326S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L326S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L326S20O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L326S20O0.localLedger at h
  simp at h
theorem linksP113L326S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L326S23O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L326S23O0.localLedger at h
  simp at h
theorem linksP113L326S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L326S27O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L326S27O0.localLedger at h
  simp at h
theorem linksP113L345S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L345S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L345S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L345S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L345S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L345S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L345S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L345S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L345S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L361S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L361S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L361S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L368S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L368S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L368S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L371S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L371S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L371S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L371S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L371S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L371S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L373S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L373S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L373S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L378S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L378S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L378S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0005
