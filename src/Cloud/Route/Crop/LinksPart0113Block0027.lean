import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0027
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,2894,3,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8256633664299068,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,2894,4,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8256633664299068,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((113,2905,1,0),[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-12835894485985329,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,2905,2,0),[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-12842619621236888,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,2905,3,0),[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8905631193640771),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,2916,0,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-10702136540549253,-9687242798473938),(4079545190056917,4759469388399736),(-3229080932824647,-2690900777353873)]),((113,2916,2,0),[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7210486381961682,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2690900777353873)]),((113,2916,3,0),[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6661143064022551),(8159090380113834,9518938776799473),(-11178675747776222,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2690900777353873)]),((113,2934,0,0),[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-11271044936421561,-10763603109415486),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]),((113,2940,2,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11312693505199543,-10763603109415486),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((113,2940,7,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11297624821134331,-10763603109415486),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((113,2940,8,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-11281633799865434,-10763603109415486),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((113,2944,0,0),[(63668139768255964,64847179393594037),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-11628864934015402,-10763603109415486),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]),((113,2956,0,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(17678029156913308,17848010206499012),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11641921049479134,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((113,2965,0,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9768225446109403,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2965,1,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-10329838010585371,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L2894S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2894S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2894S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L2894S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2894S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2894S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L2905S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2905S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2905S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L2905S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2905S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2905S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L2905S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2905S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2905S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L2916S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2916S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2916S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L2916S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2916S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2916S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L2916S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2916S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2916S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L2934S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2934S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2934S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L2940S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2940S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2940S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L2940S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2940S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2940S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L2940S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2940S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2940S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L2944S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2944S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2944S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L2956S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2956S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2956S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L2965S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2965S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2965S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L2965S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2965S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2965S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0027
