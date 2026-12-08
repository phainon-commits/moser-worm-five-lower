import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0017
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,2551,4,0),[(66026219018932111,68384298269608258),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8879972565267777,-8610882487532389),(10198862975142293,10878787173485113),(-12916323731298583,-11890163784395437),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,2620,0,0),[(66026219018932111,70742377520284405),(314361440105763814,314803579965265592),(3537118876014220,7074237752028440),(16318629679038526,17678029156913308),(-8745427526400083,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-12109053498092422),(4079545190056917,5439393586742556),(-4103971093139910,-2152720621883098)]),((625,2620,1,0),[(66026219018932111,70742377520284405),(314361440105763814,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8745427526400083,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-12109053498092422),(2719696793371278,4079545190056917),(-4175750544864851,-2152720621883098)]),((625,2622,0,0),[(68384298269608258,70742377520284405),(314803579965265592,315687859684269147),(5305678314021330,7074237752028440),(16494214580158566,17678029156913308),(-8745427526400083,-8610882487532389),(10878787173485113,11218749272656522),(-12378143575827809,-12243598536960116),(4079545190056917,5293902819196517),(-3229080932824647,-2152720621883098)]),((625,2789,1,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9941036129858983,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,2789,4,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9833787048044812,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,2864,0,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-14744967485723920,-12916323731298583),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,2953,0,0),[(70742377520284405,75458536021636699),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10440638811209672,-8610882487532389),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2953,1,0),[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10306049637065630,-8610882487532389),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,2953,2,0),[(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10062453896388832,-8610882487532389),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,2976,0,0),[(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-15153694011777736,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,3019,2,0),[(70742377520284405,75458536021636699),(318340698841279812,321877817717294032),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10272280566195695,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,3019,4,0),[(70742377520284405,75458536021636699),(318340698841279812,321877817717294032),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10159451344299227,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,3019,6,0),[(70742377520284405,75458536021636699),(318340698841279812,321877817717294032),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10159451344299227,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,3019,8,0),[(70742377520284405,75458536021636699),(318340698841279812,321877817717294032),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-10046622122402759,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,3019,9,0),[(70742377520284405,75458536021636699),(318340698841279812,321877817717294032),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-10046622122402759,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L2551S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2551S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2551S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L2620S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2620S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2620S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L2620S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2620S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2620S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L2622S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2622S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2622S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L2789S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2789S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2789S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L2789S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2789S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2789S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L2864S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2864S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2864S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L2953S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2953S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2953S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L2953S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2953S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2953S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L2953S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2953S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2953S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L2976S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2976S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2976S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L3019S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3019S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3019S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L3019S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3019S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3019S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L3019S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3019S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3019S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L3019S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3019S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3019S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L3019S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3019S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3019S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0017
