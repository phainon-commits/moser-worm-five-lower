import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0013
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,2614,1,0),[(61310060517579817,62489100142917890),(205152894808824767,206921454246831877),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7924030221738800,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8780599738769920),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]),((369,2614,2,0),[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8078496483198204,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8685279071072787),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]),((369,2614,3,0),[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6551496626054738),(6799241983428195,8159090380113834),(-10093837140320171,-9687242798473938),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]),((369,2614,7,0),[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6647274138898071),(6799241983428195,8159090380113834),(-10248209006331385,-9687242798473938),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]),((369,2616,0,0),[(61899580330248853,62489100142917890),(205152894808824767,206921454246831877),(5305678314021330,5747818173523107),(13598483966856391,14278408165199210),(-7534522176590841,-6653701676286254),(5439393586742556,6799241983428195),(-9883952824438077,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]),((369,2618,0,0),[(61899580330248853,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7857634913440373,-7534522176590841),(6119317785085375,6799241983428195),(-9687242798473938,-9093522090670608),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]),((369,2618,1,0),[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-8020086597471060,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8887881967077348),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]),((369,2619,0,0),[(61310060517579817,62489100142917890),(208468943755088098,208690013684838987),(4421398595017775,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-9421582301926785,-8610882487532389),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]),((369,2619,1,0),[(61310060517579817,62489100142917890),(208247873825337209,208468943755088098),(4421398595017775,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-9399548530821868,-8610882487532389),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]),((369,2620,0,0),[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(4863538454519552,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-9471117574372219,-8610882487532389),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]),((369,2621,0,0),[(61899580330248853,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9669683803958775,-8610882487532389),(3059658892542687,3229639942128392),(-1883630544147711,-1749085505280018)]),((369,2622,0,0),[(61899580330248853,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,5747818173523107),(14278408165199210,14958332363542030),(-7997345941368630,-7534522176590841),(5439393586742556,6799241983428195),(-9687242798473938,-8946675919780715),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]),((369,2624,2,0),[(62489100142917890,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6557073163257333),(6799241983428195,8159090380113834),(-10534095348949043,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]),((369,2635,5,0),[(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-10728183199066142,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]),((369,2635,6,0),[(61310060517579817,62489100142917890),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-10301354364238119,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]),((369,2635,7,0),[(61310060517579817,62489100142917890),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-10656188295135028,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L2614S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2614S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2614S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L2614S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2614S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2614S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L2614S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2614S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2614S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L2614S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2614S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2614S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L2616S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2616S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2616S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L2618S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2618S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2618S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L2618S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2618S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2618S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L2619S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2619S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2619S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L2619S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2619S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2619S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L2620S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2620S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2620S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L2621S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2621S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2621S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L2622S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2622S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2622S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L2624S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2624S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2624S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L2635S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2635S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2635S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L2635S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2635S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2635S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L2635S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2635S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2635S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0013
