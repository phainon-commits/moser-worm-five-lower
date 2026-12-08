import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0023
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,2969,0,0),[(61310060517579817,63668139768255964),(208468943755088098,208690013684838987),(5084608384270441,5305678314021330),(16318180760227669,16998104958570488),(-6971172303522618,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7641162371735390),(3399620991714097,3569602041299802),(-2152720621883098,-1614540466412324)]),((369,2969,1,0),[(61310060517579817,63668139768255964),(208247873825337209,208468943755088098),(5084608384270441,5305678314021330),(16318180760227669,16998104958570488),(-6951454463490079,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7663400065831435),(3399620991714097,3569602041299802),(-2152720621883098,-1614540466412324)]),((369,2989,1,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7850722428444314,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2989,4,0),[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4551826333908200),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2989,5,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-4305441243766195,-2152720621883098),(5439393586742556,8159090380113834),(-7942204588107046,-4305441243766195),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2989,6,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8047645024310866,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3034,1,0),[(60720540704910780,61310060517579817),(208690013684838987,210458573122846097),(4863538454519552,5305678314021330),(16318180760227669,16998104958570488),(-7259711806752752,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((369,3055,4,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7358914937616648,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,3060,1,0),[(63668139768255964,66026219018932111),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(7479166181771014,8159090380113834),(-8610882487532389,-7535522335996086),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,3060,2,0),[(63668139768255964,66026219018932111),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(6799241983428195,7479166181771014),(-8610882487532389,-7543760680722442),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,3136,2,0),[(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8477289149337951,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6477284509955076),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]),((369,3136,3,0),[(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8432759717950333,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6468195165043132),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]),((369,3136,4,0),[(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8423687666860958,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6468180032948384),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]),((369,3275,0,0),[(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,7516377611530217),(14958332363542030,16318180760227669),(-7494248466707102,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]),((369,3275,1,0),[(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-7216949948146884,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((369,3275,3,0),[(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-7106881973253949,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L2969S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2969S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2969S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L2969S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2969S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2969S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L2989S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2989S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2989S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L2989S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2989S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2989S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L2989S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2989S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2989S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L2989S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2989S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2989S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L3034S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3034S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3034S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L3055S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3055S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3055S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L3060S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3060S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3060S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L3060S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3060S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3060S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L3136S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3136S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3136S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L3136S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3136S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3136S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L3136S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3136S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3136S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L3275S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3275S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3275S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L3275S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3275S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3275S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L3275S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3275S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3275S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0023
