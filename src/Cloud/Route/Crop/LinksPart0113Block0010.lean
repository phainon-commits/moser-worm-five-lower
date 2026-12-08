import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0010
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,1083,4,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10066027953053113,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((113,1083,5,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9845173589054685,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((113,1083,7,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10066027953053113,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((113,1083,8,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9387057346895393,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1083,9,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9461345844044735,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-59825096874049)]),((113,1083,10,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10066027953053113,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((113,1083,11,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10066031555932815,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((113,1083,12,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10008928794961519,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((113,1083,13,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9678787560389527,-8610882487532389),(2719696793371278,4079545190056917),(-3995179978813327,-2152720621883098)]),((113,1083,14,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9975082622465964,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1083,15,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9885693735910033,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((113,1083,16,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10196950116236565,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((113,1084,0,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(6799241983428195,7479166181771014),(-10063869107535737,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,1084,1,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9996272599144697,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L1083S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L1083S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L1083S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S6O0.localLedger at h
  simp at h
theorem linksP113L1083S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L1083S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L1083S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L1083S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L1083S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S11O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L1083S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S12O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L1083S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S13O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L1083S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S14O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L1083S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S15O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L1083S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1083S16O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1083S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L1084S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1084S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1084S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L1084S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1084S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1084S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L1084S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1084S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1084S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0010
