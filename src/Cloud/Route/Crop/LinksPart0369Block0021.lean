import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0021
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0021
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,2921,3,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,3537118876014220),(16318180760227669,19037877553598947),(-8008332562731593,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2921,4,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,3537118876014220),(19037877553598947,21757574346970226),(-8266539421751462,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2936,0,0),[(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(2652839157010665,3537118876014220),(13598483966856391,16318180760227669),(-6117872760108939,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2943,0,0),[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5651954121667220,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]),((369,2943,2,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5977155087591971,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2946,0,0),[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(12238635570170752,13598483966856391),(-7592206442346023,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6599471131013310),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]),((369,2946,1,0),[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-7474707167779956,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((369,2946,4,0),[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-5403794973560000,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((369,2946,5,0),[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-7899702857415655,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((369,2946,7,0),[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-5632750052280171,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((369,2954,0,0),[(61310060517579817,66026219018932111),(208247873825337209,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-7407693605324683,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6527436595405474),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((369,2954,1,0),[(56593902016227524,61310060517579817),(208247873825337209,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-7603733495664270,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7050109956639286),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((369,2954,3,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-5516850456301747,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2954,4,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8019133275501938,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2954,6,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-5745806255597859,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2954,10,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-5974824024424844,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L2921S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2921S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2921S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L2921S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2921S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2921S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L2936S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2936S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2936S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L2943S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2943S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2943S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L2943S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2943S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2943S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L2946S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2946S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2946S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L2946S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2946S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2946S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L2946S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2946S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2946S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L2946S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2946S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2946S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L2946S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2946S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2946S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L2954S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2954S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2954S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L2954S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2954S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2954S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L2954S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2954S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2954S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L2954S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2954S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2954S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L2954S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2954S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2954S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L2954S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2954S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2954S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0021
