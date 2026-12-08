import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0006
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,1177,8,0),[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14278408165199210),(-6369292514346375,-5381801554707744),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((369,1177,9,0),[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(14278408165199210,14958332363542030),(-6432613125107204,-5381801554707744),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((369,1188,0,0),[(56593902016227524,58951981266903670),(208468943755088098,208690013684838987),(3979258735515997,4421398595017775),(15638256561884849,16318180760227669),(-5381801554707744,-4502288179159005),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]),((369,1200,1,0),[(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6487853197272619),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]),((369,1200,3,0),[(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5445468762495894),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]),((369,1200,12,0),[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-5381801554707744,-4599348317176213),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]),((369,1212,4,0),[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-6335220801581481,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6608401949218371),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]),((369,1212,5,0),[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6398596176113779,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]),((369,1241,21,0),[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-6458161865649292,-6189071787913905),(6119317785085375,6799241983428195),(-7534522176590841,-6821058320743103),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1241,24,0),[(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-6458161865649292,-6189071787913905),(5439393586742556,6119317785085375),(-7534522176590841,-6602634459391575),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1241,25,0),[(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-6458161865649292,-6189071787913905),(6119317785085375,6799241983428195),(-7534522176590841,-6629077434675673),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1241,36,0),[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-6458161865649292,-6189071787913905),(6799241983428195,7479166181771014),(-7534522176590841,-6847501296027202),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1241,38,0),[(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-6458161865649292,-6189071787913905),(6799241983428195,7479166181771014),(-7534522176590841,-6655520409959772),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1245,0,0),[(60131020892241743,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-6189071787913905,-5919981710178518),(5439393586742556,6799241983428195),(-8561083484292777,-7534522176590841),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1245,9,0),[(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6189071787913905,-5919981710178518),(6799241983428195,8159090380113834),(-7534522176590841,-6472891158446584),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1246,0,0),[(60131020892241743,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-5919981710178518,-5785436671310825),(6799241983428195,8159090380113834),(-8093640827737156,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L1177S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1177S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1177S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L1177S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1177S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1177S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L1188S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1188S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1188S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L1200S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1200S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1200S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L1200S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1200S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1200S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L1200S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1200S12O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1200S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L1212S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1212S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1212S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L1212S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1212S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1212S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L1241S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1241S21O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1241S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L1241S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1241S24O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1241S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L1241S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1241S25O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1241S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L1241S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1241S36O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1241S36O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L1241S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1241S38O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1241S38O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L1245S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1245S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1245S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L1245S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1245S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1245S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L1246S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0006
