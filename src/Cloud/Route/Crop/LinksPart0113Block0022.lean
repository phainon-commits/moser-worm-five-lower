import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0022
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,2044,3,0),[(66026219018932111,68384298269608258),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-14927044055490837,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2066,0,0),[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-15599071191887063,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((113,2066,4,0),[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-16772488758542058,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((113,2066,5,0),[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12477124048726128,-8610882487532389),(10878787173485113,13598483966856391),(-16149511946983391,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,2066,7,0),[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-16573400111398727,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((113,2066,8,0),[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12010486996071851,-8610882487532389),(10878787173485113,13598483966856391),(-15811940853890148,-12916323731298583),(8159090380113834,10878787173485113),(-2152720621883098,0)]),((113,2066,9,0),[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17179872851618947,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]),((113,2066,10,0),[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12440964106886015,-8610882487532389),(10878787173485113,13598483966856391),(-16100856497761160,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((113,2066,11,0),[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12103050019645152,-8610882487532389),(10878787173485113,13598483966856391),(-15811940853890148,-12916323731298583),(8159090380113834,10878787173485113),(-2152720621883098,0)]),((113,2067,0,0),[(73100456770960552,75458536021636699),(90196531338362613,91965090776369723),(7074237752028440,7516377611530217),(16318180760227669,17678029156913308),(-10432496303083386,-8610882487532389),(12238635570170752,13598483966856391),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2109,0,0),[(73100456770960552,75458536021636699),(85775132743344838,86659412462348393),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-10410378945169384,-9687242798473938),(10878787173485113,11558711371827932),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-3062637978660198,-2152720621883098)]),((113,2109,2,0),[(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-10676050250355642,-9687242798473938),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,2134,2,0),[(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4161037104738247,-2152720621883098)]),((113,2159,0,0),[(73100456770960552,75458536021636699),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(17678029156913308,18789681295830799),(-9149062643003164,-8610882487532389),(11558711371827932,11728692421413637),(-12378143575827809,-12243598536960116),(4079545190056917,5336516959734607),(-2152720621883098,-1777724976174375)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L2044S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2044S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2044S2O0.localLedger at h
  simp at h
theorem linksP113L2044S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2044S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2044S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L2044S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2044S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2044S4O0.localLedger at h
  simp at h
theorem linksP113L2066S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2066S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2066S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L2066S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2066S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2066S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L2066S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2066S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2066S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L2066S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2066S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2066S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L2066S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2066S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2066S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L2066S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2066S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2066S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L2066S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2066S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2066S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L2066S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2066S11O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2066S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L2067S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2067S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2067S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L2109S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2109S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2109S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L2109S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2109S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2109S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L2134S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2134S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2134S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L2159S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2159S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2159S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0022
