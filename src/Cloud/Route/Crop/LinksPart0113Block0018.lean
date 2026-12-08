import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0018
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,1348,3,0),[(58951981266903670,60131020892241743),(84006573305337727,84448713164839505),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6189071787913905,-5919981710178518),(0,2332525215709999),(-8072702332061615,-7803612254326228),(0,2719696793371278),(-2152720621883098,0)]),((113,1349,1,0),[(60131020892241743,60720540704910780),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6189071787913905,-5919981710178518),(0,2605227180346537),(-8072702332061615,-7803612254326228),(0,2719696793371278),(-2152720621883098,0)]),((113,1371,0,0),[(62489100142917890,63078619955586927),(84448713164839505,84890853024341283),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,-35258501338698)]),((113,1387,0,0),[(61310060517579817,61899580330248853),(84448713164839505,84890853024341283),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-5919981710178518,-5650891632443131),(2719696793371278,4079545190056917),(-8610882487532389,-7774412715782207),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,1388,0,0),[(61310060517579817,61899580330248853),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-5919981710178518,-5650891632443131),(4079545190056917,5439393586742556),(-8610882487532389,-7841874476472396),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,1392,0,0),[(62489100142917890,63078619955586927),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5785436671310825),(2039772595028458,2719696793371278),(-8610882487532389,-8156161599204163),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,1392,1,0),[(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-8610882487532389,-7685207576091073),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,1395,0,0),[(62489100142917890,63078619955586927),(84448713164839505,84890853024341283),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5650891632443131),(3399620991714097,4079545190056917),(-8610882487532389,-7928850154203996),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,1397,0,0),[(62489100142917890,63078619955586927),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5650891632443131),(4079545190056917,5439393586742556),(-8610882487532389,-8028409970158380),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,1397,1,0),[(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-7574341923632139),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((113,1406,1,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8476337448664696),(1359848396685639,2719696793371278),(-2152720621883098,-1215595758749155)]),((113,1409,0,0),[(60131020892241743,61310060517579817),(84669783094590394,84890853024341283),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-5919981710178518,-5785436671310825),(5609374636328260,5779355685913965),(-8610882487532389,-8223749460683918),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,1409,1,0),[(60131020892241743,61310060517579817),(84669783094590394,84890853024341283),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-5919981710178518,-5785436671310825),(5439393586742556,5609374636328260),(-8610882487532389,-8131437918113809),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,1409,2,0),[(60131020892241743,61310060517579817),(84448713164839505,84669783094590394),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-5919981710178518,-5785436671310825),(5609374636328260,5779355685913965),(-8610882487532389,-8224426802067875),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,1409,3,0),[(60131020892241743,61310060517579817),(84448713164839505,84669783094590394),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-5919981710178518,-5785436671310825),(5439393586742556,5609374636328260),(-8610882487532389,-8132317020761072),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,1409,4,0),[(60131020892241743,61310060517579817),(84227643235088616,84448713164839505),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-5919981710178518,-5785436671310825),(5439393586742556,5609374636328260),(-8610882487532389,-8132803409520828),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L1348S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1348S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1348S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L1349S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1349S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1349S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L1371S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1371S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1371S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L1387S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1387S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1387S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L1388S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1388S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1388S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L1392S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1392S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1392S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L1392S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1392S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1392S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L1395S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1395S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1395S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L1397S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1397S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1397S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L1397S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1397S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1397S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L1406S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1406S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1406S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L1409S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1409S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1409S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L1409S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1409S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1409S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L1409S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1409S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1409S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L1409S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1409S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1409S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L1409S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1409S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1409S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0018
