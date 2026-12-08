import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0013
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,1163,0,0),[(66026219018932111,67205258644270184),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(4079545190056917,5439393586742556),(-10763603109415486,-8903451451421123),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((113,1164,0,0),[(68384298269608258,69563337894946331),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(-7534522176590841,-7265432098855454),(2719696793371278,5439393586742556),(-10763603109415486,-9480418768610633),(0,2719696793371278),(-2152720621883098,0)]),((113,1164,1,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-10763603109415486,-8651428575121590),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1166,0,0),[(68384298269608258,68973818082277294),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-7534522176590841,-7265432098855454),(4079545190056917,5439393586742556),(-10763603109415486,-9624349489245752),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((113,1166,1,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9122527433998695),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1166,2,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9122527433998695),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1166,3,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9235657136062302),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1167,0,0),[(68384298269608258,69563337894946331),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-7265432098855454),(4079545190056917,5439393586742556),(-10763603109415486,-9618131639456219),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((113,1167,1,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9191405126411729),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1167,2,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9191405126411729),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1167,3,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9235657856638242),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1169,0,0),[(68384298269608258,69563337894946331),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-10763603109415486,-8768009835939613),(0,2719696793371278),(-2152720621883098,0)]),((113,1172,3,0),[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8991902868678620),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1187,0,0),[(66026219018932111,68384298269608258),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8628981193426894),(0,2719696793371278),(-2152720621883098,0)]),((113,1187,1,0),[(66026219018932111,68384298269608258),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8834421717484669),(0,2719696793371278),(-2152720621883098,0)]),((113,1189,0,0),[(68384298269608258,69563337894946331),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-10763603109415486,-9401716743826468),(0,2719696793371278),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L1163S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1163S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1163S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L1164S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1164S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1164S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L1164S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1164S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1164S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L1166S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1166S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1166S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L1166S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1166S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1166S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L1166S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1166S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1166S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L1166S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1166S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1166S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L1167S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1167S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1167S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L1167S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1167S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1167S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L1167S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1167S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1167S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L1167S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1167S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1167S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L1169S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1169S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1169S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L1172S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1172S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1172S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L1187S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1187S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1187S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L1187S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1187S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1187S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L1189S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1189S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1189S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0013
