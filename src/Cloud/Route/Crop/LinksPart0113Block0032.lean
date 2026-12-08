import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0032
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0032
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,3689,1,0),[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7452434165462833,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]),((113,3690,4,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10727251494375232,-9687242798473938),(3059658892542687,3399620991714097),(-2152720621883098,-1614540466412324)]),((113,3690,7,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,4863538454519552),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10705013800279187,-9687242798473938),(2719696793371278,3059658892542687),(-2152720621883098,-1614540466412324)]),((113,3691,0,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-10676079073393257,-9687242798473938),(3399620991714097,3739583090885507),(-2152720621883098,-1614540466412324)]),((113,3691,1,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10614061984508574,-9687242798473938),(3399620991714097,3739583090885507),(-2152720621883098,-1614540466412324)]),((113,3691,3,0),[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7451976599740692,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]),((113,3691,5,0),[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7403957419073817,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8898823912732008),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]),((113,3691,6,0),[(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7524720182073861,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8827280809915510),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]),((113,3699,0,0),[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8389316194504866,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((113,3699,1,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12271357824343301,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,3699,2,0),[(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12719133081182211,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,3713,2,0),[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-9687242798473938,-8833496497977222),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]),((113,3721,3,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-10444081002476864,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((113,3726,1,0),[(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(16998104958570488,17338067057741898),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-10309018409939993,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)]),((113,3731,3,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16998104958570488,17338067057741898),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8920542071575039),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]),((113,3731,5,0),[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16998104958570488,17338067057741898),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8796209575366356),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L3689S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3689S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3689S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L3690S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3690S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3690S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L3690S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3690S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3690S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L3691S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3691S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3691S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L3691S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3691S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3691S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L3691S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3691S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3691S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L3691S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3691S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3691S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L3691S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3691S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3691S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L3699S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3699S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3699S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L3699S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3699S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3699S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L3699S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3699S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3699S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L3713S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3713S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3713S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L3721S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3721S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3721S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L3726S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3726S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3726S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L3731S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3731S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3731S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L3731S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3731S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3731S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0032
