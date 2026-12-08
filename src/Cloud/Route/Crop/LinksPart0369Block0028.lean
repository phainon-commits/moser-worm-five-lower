import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0028
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0028
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,3880,5,0),[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(19037877553598947,20833460203015774),(-12916323731298583,-10763603109415486),(13598483966856391,14958332363542030),(-15427119434658415,-15069044353181680),(5439393586742556,6799241983428195),(-4305441243766195,-2438350439465980)]),((369,3880,6,0),[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(19037877553598947,21731415999182578),(-10763603109415486,-9068434518730363),(13598483966856391,14958332363542030),(-15841702081379693,-15069044353181680),(5439393586742556,6799241983428195),(-4305441243766195,-2399358634180176)]),((369,3881,0,0),[(70742377520284405,75458536021636699),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-11791417498677742,-10763603109415486),(13598483966856391,14958332363542030),(-15069044353181680,-14094082767994362),(5439393586742556,5779355685913965),(-4305441243766195,-2396938219596442)]),((369,3881,3,0),[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(13598483966856391,14958332363542030),(-15069044353181680,-13076445793314023),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((369,3881,7,0),[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-12809116442888954,-10763603109415486),(13598483966856391,14958332363542030),(-15069044353181680,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((369,3881,8,0),[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-14600175676840048,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((369,3884,0,0),[(70742377520284405,75458536021636699),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9880084772790121,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11847510732756566),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]),((369,3917,0,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-11980794223296642,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]),((369,3917,1,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15590038051898468,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((369,3917,2,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(16318180760227669,20990089633448197),(-12449923748128691,-8610882487532389),(1489068739641900,5439393586742556),(-14804633335315146,-12722611301246420),(5439393586742556,8159090380113834),(-4305441243766195,-2355377561083186)]),((369,3917,3,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15590120197555671,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((369,3917,4,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14893424143840561,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((369,3917,5,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14751824486372570,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((369,3917,6,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15023666083336295,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((369,3917,7,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14892178268039646,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((369,3917,8,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8448587168480764,-4305441243766195),(0,5439393586742556),(-8610882487532389,-2920789722492774),(5439393586742556,8159090380113834),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L3880S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3880S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3880S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L3880S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3880S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3880S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L3881S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3881S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3881S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L3881S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3881S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3881S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L3881S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3881S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3881S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L3881S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3881S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3881S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L3884S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3884S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3884S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L3917S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3917S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3917S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L3917S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3917S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3917S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L3917S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3917S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3917S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L3917S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3917S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3917S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L3917S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3917S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3917S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L3917S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3917S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3917S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L3917S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3917S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3917S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L3917S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3917S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3917S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L3917S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3917S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3917S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0028
