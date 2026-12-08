import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0005
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,793,0,0),[(63668139768255964,64847179393594037),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-7389995539653028,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((369,796,0,0),[(64847179393594037,66026219018932111),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(12440645612320366,13598483966856391),(-7265432098855454,-6996342021120067),(5439393586742556,6600039665430270),(-8610882487532389,-8476337448664696),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,796,1,0),[(64847179393594037,66026219018932111),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-30233925306433)]),((369,812,1,0),[(64847179393594037,66026219018932111),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-679970044987026)]),((369,812,3,0),[(64847179393594037,66026219018932111),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-10150753272122)]),((369,827,0,0),[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7265432098855454,-6996342021120067),(4079545190056917,5439393586742556),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-3977938037711931,-2152720621883098)]),((369,928,4,0),[(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4451758511915849),(679924198342819,1359848396685639),(-2152720621883098,0)]),((369,928,8,0),[(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,3537118876014220),(10878787173485113,12238635570170752),(-5454874440245666,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]),((369,941,9,0),[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,11558711371827932),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-6458161865649292,-5571923354848994),(679924198342819,1359848396685639),(-1076360310941549,0)]),((369,949,4,0),[(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-5381801554707744,-4644043481030119),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-1076360310941549,0)]),((369,949,6,0),[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4402404104031451),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]),((369,949,8,0),[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-6458161865649292,-5530656691319413),(1019886297514229,1359848396685639),(-1076360310941549,0)]),((369,1030,0,0),[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,5747818173523107),(13598483966856391,14958332363542030),(-6458161865649292,-5614472643552450),(5439393586742556,6799241983428195),(-8542135219364563,-8072702332061615),(1359848396685639,2039772595028458),(-2287265660750792,-2152720621883098)]),((369,1177,2,0),[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(4079545190056917,4759469388399736),(-8403617465193574,-7534522176590841),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((369,1177,4,0),[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(4759469388399736,5439393586742556),(-8466938075954403,-7534522176590841),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((369,1177,7,0),[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14278408165199210),(-6369291793770434,-5381801554707744),(4079545190056917,4759469388399736),(-7534522176590841,-6996342021120067),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L793S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L793S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L793S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L796S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L796S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L796S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L796S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L796S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L796S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L812S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L812S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L812S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L812S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L812S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L812S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L827S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L827S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L827S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L928S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L928S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L928S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L928S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L928S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L928S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L941S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L941S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L941S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L949S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L949S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L949S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L949S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L949S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L949S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L949S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L949S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L949S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L1030S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1030S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1030S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L1177S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1177S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1177S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L1177S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1177S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1177S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L1177S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1177S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1177S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0005
