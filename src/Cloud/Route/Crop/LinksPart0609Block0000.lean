import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0609Block0000
import Cloud.Route.Crop.Target0609
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0609Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((609,54,4,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8240333515951748,-4305441243766195),(0,5439393586742556),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]),((609,62,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-11003767467464198,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]),((609,67,8,0),[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-7495305551611638,-4305441243766195),(5439393586742556,10878787173485113),(-11284772628661727,-10763603109415486),(-5439393586742557,0),(-7644990791706626,-4305441243766195)]),((609,78,0,0),[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(111691432486609,5439393586742556),(-7508178640786514,-4305441243766195),(0,5327083179523162),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]),((609,78,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(649432036633752,5439393586742556),(-7223422161243371,-4305441243766195),(0,4783905829905857),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]),((609,78,2,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-7784713348849930,-4305441243766195),(0,5439393586742556),(-10763603109415486,-10225422953944712),(-5439393586742557,0),(-4305441243766195,0)]),((609,100,0,0),[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(1246776520841248,5439393586742556),(-6825847989018806,-4305441243766195),(0,4193435640169580),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(-4305441243766195,0)]),((609,118,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8400498812523612,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-4305441243766195,0)]),((609,135,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,-34078197948357),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]),((609,174,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-12613820186919839,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]),((609,196,1,0),[(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-13579484901324382,-12916323731298583),(10878787173485113,21607886945147418),(-17221764975064777,-11029788905823173),(-5439393586742557,0),(-7500312113245394,0)]),((609,426,0,0),[(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-11301783264886261,-10763603109415486),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6462083960492776,0)]),((609,426,1,0),[(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,16948004484371822),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-6371029822938629,0)]),((609,711,2,0),[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12362360801005681,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]),((609,835,0,0),[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(1671218808154735,5439393586742556),(-6996342021120067,-6458161865649292),(0,3836152471651322),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0609.rows batchQueries = true := by native_decide
theorem linksP609L54S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L54S4O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L54S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP609L62S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L62S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L62S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP609L67S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L67S8O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L67S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP609L78S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L78S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L78S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP609L78S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L78S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L78S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP609L78S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L78S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L78S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP609L100S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L100S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L100S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP609L118S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L118S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L118S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP609L135S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L135S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L135S0O0.localLedger at h
  simp at h
theorem linksP609L135S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L135S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L135S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP609L174S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L174S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L174S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP609L196S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L196S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L196S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP609L426S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L426S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L426S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP609L426S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L426S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L426S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP609L711S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L711S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L711S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP609L835S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L835S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L835S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0609Block0000
