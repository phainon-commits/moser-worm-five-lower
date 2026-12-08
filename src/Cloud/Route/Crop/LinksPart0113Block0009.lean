import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0009
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,952,3,0),[(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-291731654646014)]),((113,953,0,0),[(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5785436671310825),(1501902917715995,2719696793371278),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,960,6,0),[(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9184107133287569,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,977,8,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10710361194332742,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((113,1043,0,0),[(63668139768255964,64847179393594037),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-6189071787913905),(2719696793371278,4079545190056917),(-9687242798473938,-9022115897282783),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,1060,1,0),[(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-151749690164174)]),((113,1066,1,0),[(63668139768255964,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-6189071787913905),(6119317785085375,6799241983428195),(-10763603109415486,-8932056875102300),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1083,2,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9032869052041064,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-899232656733156)]),((113,1083,3,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10066027953053113,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L952S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L952S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L952S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L953S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L953S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L953S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L960S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L960S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L960S1O0.localLedger at h
  simp at h
theorem linksP113L960S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L960S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L960S4O0.localLedger at h
  simp at h
theorem linksP113L960S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L960S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L960S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L977S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L977S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L977S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L980S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L980S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L980S4O0.localLedger at h
  simp at h
theorem linksP113L1043S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1043S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1043S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L1060S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1060S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1060S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L1065S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1065S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1065S8O0.localLedger at h
  simp at h
theorem linksP113L1065S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1065S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1065S9O0.localLedger at h
  simp at h
theorem linksP113L1066S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1066S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1066S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L1066S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1066S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1066S3O0.localLedger at h
  simp at h
theorem linksP113L1083S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S1O0.localLedger at h
  simp at h
theorem linksP113L1083S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L1083S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0009
