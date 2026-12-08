import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0004
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,230,0,0),[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-6458161865649292,-5511421637166929),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-367532640694212)]),((113,250,0,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12691929898281012,-8610882487532389),(0,5439393586742556),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((113,250,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-9767134494135669,-8610882487532389),(0,5439393586742556),(-11481507154207839,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,250,10,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-11423163561467209,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,250,12,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-11653921521190210,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((113,250,13,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-11653206709857354,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((113,268,0,0),[(71921417145622478,73100456770960552),(83564433445835949,84006573305337727),(0,3537118876014220),(12348004766545504,13598483966856391),(-9956332876209325,-9687242798473938),(5439393586742556,6690929511670010),(-12378143575827809,-12109053498092422),(0,2719696793371278),(-4305441243766195,-3069287453438017)]),((113,268,1,0),[(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(11949646607697806,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,7088165733778538),(-12378143575827809,-11839963420357035),(2719696793371278,5006251786100870),(-4305441243766195,-2152720621883098)]),((113,280,0,0),[(71921417145622478,73100456770960552),(83564433445835949,84006573305337727),(7074237752028440,10611356628042660),(16493135877975818,19037877553598947),(-10494513031680099,-10225422953944712),(9518938776799473,10878787173485113),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4223014561946209,-2152720621883098)]),((113,280,1,0),[(71921417145622478,73100456770960552),(83122293586334172,83564433445835949),(7074237752028440,10611356628042660),(16468949746536988,19037877553598947),(-10494513031680099,-10225422953944712),(9518938776799473,10878787173485113),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4215792949871728,-2152720621883098)]),((113,280,2,0),[(71921417145622478,73100456770960552),(83564433445835949,84006573305337727),(7074237752028440,10611356628042660),(16318180760227669,18428878834419729),(-10494513031680099,-10225422953944712),(8159090380113834,9518938776799473),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4140024389740847,-2152720621883098)]),((113,280,3,0),[(71921417145622478,73100456770960552),(83122293586334172,83564433445835949),(7074237752028440,10611356628042660),(16318180760227669,18181658596762823),(-10494513031680099,-10225422953944712),(8159090380113834,9518938776799473),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4023317028133257,-2152720621883098)]),((113,292,1,0),[(70742377520284405,73100456770960552),(84448713164839505,84890853024341283),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-10225422953944712,-9687242798473938),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4061339658779250,-2152720621883098)]),((113,292,2,0),[(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10225422953944712,-9687242798473938),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4215387265617294,-2152720621883098)]),((113,314,4,0),[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(4079545190056917,4759469388399736),(-12132922936405455,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((113,314,7,0),[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(4079545190056917,4759469388399736),(-12676137755971660,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L230S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L230S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L230S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L250S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L250S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L250S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L250S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L250S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L250S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L250S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L250S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L250S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L250S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L250S12O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L250S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L250S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L250S13O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L250S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L268S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L268S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L268S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L268S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L268S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L268S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L280S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L280S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L280S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L280S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L280S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L280S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L280S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L280S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L280S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L280S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L280S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L280S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L292S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L292S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L292S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L292S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L292S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L292S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L314S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L314S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L314S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L314S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L314S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L314S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0004
