import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0026
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,2818,0,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-10647602632805408,-9687242798473938),(3399620991714097,3569602041299802),(-3229080932824647,-2152720621883098)]),((113,2818,1,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(4079545190056917,4759469388399736),(-10580148077874623,-9687242798473938),(3399620991714097,3569602041299802),(-3229080932824647,-2152720621883098)]),((113,2818,3,0),[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7314018012499437,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]),((113,2818,4,0),[(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7443041458079989,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]),((113,2819,0,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(5084608384270441,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-10641494310558813,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]),((113,2819,1,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(5084608384270441,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,4759469388399736),(-10574054887722776,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]),((113,2819,3,0),[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7381499949315956,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]),((113,2819,4,0),[(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7510522674320568,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]),((113,2823,1,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7423402160824952,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3739583090885507,3909564140471212),(-2690900777353873,-2152720621883098)]),((113,2858,0,0),[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-11821967036246062,-10763603109415486),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]),((113,2858,1,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-12521301118478901,-10763603109415486),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((113,2862,0,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10598741098864230,-9687242798473938),(2719696793371278,4079545190056917),(-2287265660750792,-2152720621883098)]),((113,2862,1,0),[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10555167871749495,-9687242798473938),(2719696793371278,4079545190056917),(-2421810699618486,-2287265660750792)]),((113,2894,0,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(17678029156913308,17848010206499012),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-11764947862083850,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((113,2894,1,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8256633664299068,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,2894,2,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8256633664299068,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L2818S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2818S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2818S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L2818S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2818S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2818S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L2818S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2818S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2818S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L2818S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2818S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2818S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L2819S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2819S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2819S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L2819S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2819S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2819S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L2819S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2819S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2819S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L2819S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2819S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2819S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L2823S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2823S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2823S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L2858S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2858S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2858S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L2858S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2858S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2858S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L2862S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2862S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2862S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L2862S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2862S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2862S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L2894S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2894S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2894S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L2894S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2894S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2894S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L2894S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2894S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2894S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0026
