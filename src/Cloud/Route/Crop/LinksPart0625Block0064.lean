import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0064
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0064
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,10849,0,0),[(67205258644270184,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12556703735005675,-10763603109415486),(5439393586742556,6119317785085375),(-1076360310941549,-538180155470775)]),((625,10849,1,0),[(67205258644270184,68384298269608258),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12302532101251930,-10763603109415486),(5439393586742556,6119317785085375),(-1076360310941549,-538180155470775)]),((625,10849,2,0),[(66026219018932111,68384298269608258),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8995002786374132),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((625,10877,0,0),[(69563337894946331,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12352105564222203,-10763603109415486),(6799241983428195,7479166181771014),(-2152720621883098,0)]),((625,10877,1,0),[(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12620432912324699,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((625,10933,4,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-5830151831147074),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((625,10933,5,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4618561033474546),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((625,10933,6,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4854471111171259),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((625,10934,3,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-5666139379629525),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,10934,4,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4465402617346930),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,11027,1,0),[(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8554049942538735,-6458161865649292),(16318180760227669,19037877553598947),(-10763603109415486,-8786805338768466),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,11479,0,0),[(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(13598483966856391,16318180760227669),(-8610882487532389,-5487409164529729),(5439393586742556,10878787173485113),(-15099198294558732,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,11479,3,0),[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(-8447365792261821,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4793230082574364),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,11524,0,0),[(73100456770960552,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-12916323731298583,-10321294862236233),(8159090380113834,9518938776799473),(-2152720621883098,0)]),((625,11628,0,0),[(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(21077650148627406,21757574346970226),(-10166328521074207,-8610882487532389),(19037877553598947,21757574346970226),(-17018497708043186,-14247727572881734),(10878787173485113,11218749272656522),(-4843621399236970,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L10849S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10849S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10849S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L10849S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10849S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10849S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L10849S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10849S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10849S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L10877S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10877S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10877S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L10877S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10877S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10877S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L10933S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10933S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10933S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L10933S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10933S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10933S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L10933S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10933S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10933S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L10934S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10934S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10934S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L10934S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10934S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10934S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L11027S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L11027S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L11027S0O0.localLedger at h
  simp at h
theorem linksP625L11027S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L11027S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L11027S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L11479S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L11479S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L11479S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L11479S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L11479S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L11479S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L11524S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L11524S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L11524S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L11628S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L11628S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L11628S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0064
