import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0015
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,2665,16,0),[(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10291561737208364,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2665,17,0),[(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10708381772224520,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2672,0,0),[(61310060517579817,63668139768255964),(208468943755088098,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-9637959007031697,-8610882487532389),(2719696793371278,3399620991714097),(-2018175583015405,-1883630544147711)]),((369,2672,4,0),[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8193996880105659,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]),((369,2672,5,0),[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8169705544579533,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]),((369,2672,7,0),[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8388686411132975,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]),((369,2672,9,0),[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8388686411132975,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]),((369,2672,10,0),[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8670840890955407),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]),((369,2672,11,0),[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7907934716958548,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8840030680604581),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]),((369,2672,12,0),[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8697593713893869),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]),((369,2672,13,0),[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7883887656676211,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8867071733919195),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]),((369,2672,15,0),[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8324020485091457,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]),((369,2672,17,0),[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8324020485091457,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]),((369,2681,13,0),[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10520529786295463,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]),((369,2683,3,0),[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8191999443598927,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2683,12,0),[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8191999443598927,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L2665S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2665S16O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2665S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L2665S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2665S17O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2665S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L2672S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L2672S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L2672S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L2672S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L2672S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L2672S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L2672S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S11O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L2672S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S12O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L2672S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S13O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L2672S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S15O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L2672S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2672S17O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2672S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L2681S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2681S13O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2681S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L2683S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2683S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2683S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L2683S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2683S12O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2683S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0015
