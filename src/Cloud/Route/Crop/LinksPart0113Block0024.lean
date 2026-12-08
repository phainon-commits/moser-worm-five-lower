import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0024
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0024
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,2650,1,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12259119562571900,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]),((113,2650,2,0),[(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-12710521478118738,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]),((113,2650,3,0),[(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12610151734807368,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]),((113,2650,8,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-12158749819260530,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]),((113,2668,0,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-10732868383830489,-9687242798473938),(2379734694199868,2719696793371278),(-2825445816221567,-2690900777353873)]),((113,2668,1,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4079545190056917,4759469388399736),(-10712741977239755,-9687242798473938),(2379734694199868,2719696793371278),(-2825445816221567,-2690900777353873)]),((113,2670,4,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7450386288640275,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]),((113,2673,1,0),[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7311575260061551,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]),((113,2673,4,0),[(62489100142917890,63668139768255964),(88427971900355503,90196531338362613),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7457817588313406,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]),((113,2674,0,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6861796982252374),(4759469388399736,5439393586742556),(-10604945978286836,-9687242798473938),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]),((113,2674,1,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6861796982252374),(4079545190056917,4759469388399736),(-10643793668384564,-9687242798473938),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]),((113,2674,6,0),[(62489100142917890,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10564343685774285,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]),((113,2693,1,0),[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7451391492077104,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((113,2783,0,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-10891450575061339,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2783,1,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-11453063139537307,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2783,2,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-12014675704013275,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L2650S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2650S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2650S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L2650S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2650S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2650S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L2650S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2650S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2650S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L2650S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2650S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2650S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L2668S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2668S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2668S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L2668S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2668S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2668S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L2670S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2670S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2670S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L2673S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2673S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2673S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L2673S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2673S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2673S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L2674S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2674S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2674S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L2674S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2674S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2674S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L2674S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2674S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2674S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L2693S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2693S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2693S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L2783S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2783S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2783S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L2783S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2783S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2783S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L2783S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2783S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2783S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0024
