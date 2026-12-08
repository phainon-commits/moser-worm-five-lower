import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0031
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,3632,9,0),[(58951981266903670,61310060517579817),(91965090776369723,99039328528398163),(0,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-11728175430694414,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,3646,1,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6585422061903735),(5439393586742556,6799241983428195),(-12770286046613795,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,3651,5,0),[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8801800524087759),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((113,3651,6,0),[(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8662676044974970),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((113,3653,1,0),[(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10383516594687985,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]),((113,3655,2,0),[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8786048013455127),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]),((113,3655,3,0),[(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8646842109261075),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]),((113,3658,4,0),[(61310060517579817,62489100142917890),(85775132743344838,86659412462348393),(4421398595017775,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(4929450437985441,5099431487571146),(-10201192146797578,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]),((113,3658,5,0),[(61310060517579817,62489100142917890),(85775132743344838,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(4929450437985441,5099431487571146),(-10209295743823083,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]),((113,3658,15,0),[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-9149062643003164,-8620979197608982),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]),((113,3664,0,0),[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(16998104958570488,17168086008156193),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-10529517529999814,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1883630544147711)]),((113,3664,1,0),[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16998104958570488,17338067057741898),(-7471084111951729,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]),((113,3672,3,0),[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10758559798408771,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]),((113,3672,4,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8859492716178285),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]),((113,3677,1,0),[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6676729121612955),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L3632S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3632S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3632S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L3646S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3646S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3646S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L3651S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3651S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3651S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L3651S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3651S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3651S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L3653S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3653S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3653S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L3655S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3655S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3655S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L3655S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3655S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3655S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L3658S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3658S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3658S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L3658S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3658S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3658S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L3658S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3658S15O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3658S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L3664S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3664S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3664S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L3664S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3664S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3664S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L3672S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3672S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3672S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L3672S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3672S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3672S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L3677S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3677S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3677S0O0.localLedger at h
  simp at h
theorem linksP113L3677S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3677S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3677S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0031
