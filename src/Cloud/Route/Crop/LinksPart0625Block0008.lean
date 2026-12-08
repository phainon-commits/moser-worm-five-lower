import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0008
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1734,7,0),[(62489100142917890,63668139768255964),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13852700636606409,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-104268779724762)]),((625,1734,8,0),[(62489100142917890,63668139768255964),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13852609123461981,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1742,0,0),[(64847179393594037,65436699206263074),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(11245430623468898,12238635570170752),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-10494513031680099),(1359848396685639,2719696793371278),(-2152720621883098,-870234519164473)]),((625,1748,0,0),[(58362461454234633,58951981266903670),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,-80832047263926)]),((625,1753,2,0),[(60131020892241743,61310060517579817),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,7978010006584493),(-10225422953944712,-9956332876209325),(0,2719696793371278),(-2152720621883098,0)]),((625,1753,3,0),[(60131020892241743,61310060517579817),(310382181370247816,310824321229749594),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,7921529823225684),(-10225422953944712,-9956332876209325),(0,2719696793371278),(-2152720621883098,0)]),((625,1756,0,0),[(58362461454234633,58951981266903670),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-9617302256548844,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,1756,8,0),[(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10489467198657593,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1767,0,0),[(60720540704910780,61310060517579817),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5785436671310825),(4186462626794529,5439393586742556),(-10359967992812406,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,1775,0,0),[(58951981266903670,61310060517579817),(309940041510746038,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6189071787913905,-5919981710178518),(407917319272769,2719696793371278),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)]),((625,1775,1,0),[(58951981266903670,61310060517579817),(309497901651244261,309940041510746038),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6189071787913905,-5919981710178518),(732851672099580,2719696793371278),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)]),((625,1778,3,0),[(60131020892241743,61310060517579817),(310382181370247816,310824321229749594),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6189071787913905,-5919981710178518),(2719696793371278,5385478653731499),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)]),((625,1778,4,0),[(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,3537118876014220),(13598483966856391,16162702810147974),(-6458161865649292,-5919981710178518),(2872248844845064,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,-182238699353502)]),((625,1789,0,0),[(58951981266903670,61310060517579817),(309940041510746038,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5650891632443131,-5381801554707744),(227395752385191,2719696793371278),(-9149062643003164,-8879972565267777),(0,2719696793371278),(-2152720621883098,0)]),((625,1789,1,0),[(58951981266903670,61310060517579817),(309497901651244261,309940041510746038),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5650891632443131,-5381801554707744),(626397385547647,2719696793371278),(-9149062643003164,-8879972565267777),(0,2719696793371278),(-2152720621883098,0)]),((625,1792,0,0),[(60131020892241743,61310060517579817),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5650891632443131,-5381801554707744),(118729297696293,2719696793371278),(-9149062643003164,-8879972565267777),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1734S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1734S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1734S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1734S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1734S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1734S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1742S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1742S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1742S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1748S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1748S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1748S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1753S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1753S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1753S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1753S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1753S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1753S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1756S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1756S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1756S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1756S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1756S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1756S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1767S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1767S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1767S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1775S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1775S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1775S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1775S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1775S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1775S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1778S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1778S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1778S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1778S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1778S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1778S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1789S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1789S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1789S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L1789S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1789S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1789S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L1792S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1792S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1792S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0008
