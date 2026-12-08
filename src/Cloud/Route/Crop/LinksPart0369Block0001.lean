import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0001
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,318,2,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((369,318,3,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((369,467,0,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(2652839157010665,3537118876014220),(14958332363542030,16318180760227669),(-7326806794289288,-6458161865649292),(7479166181771014,8159090380113834),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]),((369,471,1,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-8347744006776564,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]),((369,471,3,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4727610113987785),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]),((369,471,4,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4780496064555982),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]),((369,486,0,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3979258735515997,4421398595017775),(14958332363542030,16318180760227669),(-8463485796624046,-7534522176590841),(6799241983428195,8159090380113834),(-9418152720738551,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]),((369,492,1,0),[(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7733001216488611,-7534522176590841),(5439393586742556,6799241983428195),(-9149062643003164,-8879972565267777),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((369,493,6,0),[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5542159965631628),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((369,493,7,0),[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5594742553728925),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((369,494,3,0),[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8449075718968341,-7534522176590841),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((369,494,12,0),[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5607349029805860),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((369,497,3,0),[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7491051991835580,-6458161865649292),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]),((369,497,6,0),[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5507809389977807),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]),((369,498,3,0),[(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8350996686571436,-7534522176590841),(5439393586742556,6119317785085375),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]),((369,498,9,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5389093062648440),(5439393586742556,6119317785085375),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L318S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L318S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L318S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L318S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L318S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L318S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L467S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L467S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L467S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L471S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L471S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L471S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L471S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L471S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L471S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L471S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L471S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L471S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L486S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L486S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L486S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L492S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L492S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L492S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L493S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L493S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L493S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L493S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L493S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L493S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L494S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L494S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L494S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L494S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L494S12O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L494S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L497S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L497S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L497S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L497S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L497S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L497S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L498S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L498S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L498S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L498S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L498S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L498S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0001
