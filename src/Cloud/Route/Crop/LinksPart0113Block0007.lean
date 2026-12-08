import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0007
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,498,5,0),[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-11378684570395417),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,565,0,0),[(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-146825994763562)]),((113,640,0,0),[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5099431487571146,5439393586742556),(-11570873342621648,-11301783264886261),(0,2719696793371278),(-4205751003566602,-2152720621883098)]),((113,640,5,0),[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3961664550674406,-2152720621883098)]),((113,641,0,0),[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(4589488338814031,4759469388399736),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-2152720621883098,-661086631893446)]),((113,641,4,0),[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-152118625045648)]),((113,644,1,0),[(66026219018932111,70742377520284405),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-11497509704691)]),((113,644,3,0),[(66026219018932111,70742377520284405),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-11497509704691)]),((113,644,4,0),[(66026219018932111,70742377520284405),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-95580075035669)]),((113,659,0,0),[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(9518938776799473,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-452975653400626)]),((113,674,0,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(13470862401767847,16318180760227669),(-10179428591670302,-8610882487532389),(10878787173485113,13721782796878601),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-7506079603072189,-4305441243766195)]),((113,674,1,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-11583753277267957,-8610882487532389),(10878787173485113,16238343107761467),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((113,674,2,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-11583979538113236,-8610882487532389),(10878787173485113,16238423091690849),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((113,780,2,0),[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12552503497849204,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L498S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L498S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L498S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L565S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L565S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L565S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L610S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L610S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L610S0O0.localLedger at h
  simp at h
theorem linksP113L640S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L640S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L640S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L640S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L640S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L640S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L641S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L641S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L641S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L641S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L641S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L641S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L644S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L644S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L644S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L644S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L644S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L644S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L644S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L644S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L644S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L659S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L659S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L659S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L674S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L674S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L674S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L674S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L674S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L674S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L674S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L674S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L674S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L772S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L772S16O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L772S16O0.localLedger at h
  simp at h
theorem linksP113L780S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L780S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L780S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0007
