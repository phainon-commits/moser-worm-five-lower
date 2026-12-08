import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0014
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,1189,1,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-8963146124049964),(0,2719696793371278),(-2152720621883098,0)]),((113,1189,2,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-9132445441242076),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1189,3,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-8963129550803335),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1189,4,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-8963129550803335),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1189,5,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-8963146124049964),(0,2719696793371278),(-2152720621883098,0)]),((113,1189,6,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-8963131712531156),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1189,7,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-8963577028462311),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1195,0,0),[(67205258644270184,68384298269608258),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-10763603109415486,-9903548166560750),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,1211,0,0),[(70742377520284405,71921417145622478),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-402799068368255)]),((113,1211,2,0),[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8606327727013251,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1215,3,0),[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9835669912977022),(2719696793371278,4079545190056917),(-2152720621883098,-99849487482416)]),((113,1216,3,0),[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9835659104337916),(2719696793371278,5439393586742556),(-2152720621883098,-99824987900443)]),((113,1217,1,0),[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9845701050643042),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1244,0,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-7961591683782951,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]),((113,1244,1,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8440747302249437,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L1189S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1189S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1189S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L1189S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1189S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1189S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L1189S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1189S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1189S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L1189S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1189S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1189S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L1189S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1189S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1189S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L1189S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1189S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1189S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L1189S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1189S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1189S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L1195S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1195S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1195S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L1211S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1211S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1211S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L1211S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1211S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1211S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L1215S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1215S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1215S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L1216S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1216S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1216S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L1217S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1217S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1217S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L1244S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1244S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1244S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L1244S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1244S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1244S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L1244S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1244S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1244S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0014
