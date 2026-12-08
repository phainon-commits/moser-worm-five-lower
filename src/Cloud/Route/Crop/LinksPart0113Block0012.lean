import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0012
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,1132,0,0),[(68384298269608258,69563337894946331),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-10494513031680099),(1359848396685639,2719696793371278),(-3790138653826522,-2152720621883098)]),((113,1132,5,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9743495279835585),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1133,0,0),[(68384298269608258,69563337894946331),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8195051082706434,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-10494513031680099),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1133,4,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-243095660974174)]),((113,1133,5,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-9725275517183095),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1133,6,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-8493257112176756,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-10159359110578858),(2719696793371278,5439393586742556),(-2152720621883098,-488402048933433)]),((113,1142,0,0),[(66026219018932111,67205258644270184),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(2761329149190601,4079545190056917),(-9687242798473938,-9418152720738551),(1359848396685639,2719696793371278),(-2152720621883098,-820160255915636)]),((113,1142,1,0),[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-89872393011924)]),((113,1150,2,0),[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-10763603109415486,-9322254511425203),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,1150,3,0),[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-10763603109415486,-9913989311936846),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,1151,6,0),[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8712993142315714),(0,2719696793371278),(-2152720621883098,0)]),((113,1151,10,0),[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8620425795286771),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1152,1,0),[(66026219018932111,67205258644270184),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(-6996342021120067,-6458161865649292),(2039772595028458,2719696793371278),(-10763603109415486,-8641620095421147),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((113,1157,1,0),[(66026219018932111,67205258644270184),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8693198921233496),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((113,1157,2,0),[(66026219018932111,67205258644270184),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8640340352551033),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,1157,3,0),[(66026219018932111,67205258644270184),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8761344508491104),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L1132S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1132S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1132S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L1132S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1132S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1132S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L1133S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1133S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1133S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L1133S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1133S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1133S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L1133S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1133S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1133S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L1133S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1133S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1133S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L1142S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1142S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1142S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L1142S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1142S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1142S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L1150S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1150S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1150S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L1150S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1150S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1150S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L1151S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1151S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1151S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L1151S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1151S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1151S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L1152S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1152S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1152S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L1157S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1157S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1157S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L1157S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1157S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1157S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L1157S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1157S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1157S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0012
