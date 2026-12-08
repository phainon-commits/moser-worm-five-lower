import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0020
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0020
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,2785,5,0),[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-8858286472054091,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]),((369,2785,6,0),[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9333614391125283,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((369,2785,7,0),[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9479448873394884,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((369,2785,8,0),[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9381680409228283,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]),((369,2785,9,0),[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9527169735622442,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]),((369,2785,10,0),[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9267208274187750,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((369,2785,11,0),[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9461600207351689,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((369,2785,12,0),[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9362792672679061,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]),((369,2785,13,0),[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9508282719649161,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]),((369,2797,8,0),[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4388537340634792),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2797,15,0),[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4388538781786673),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2874,1,0),[(70742377520284405,75458536021636699),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10965246198267461),(2719696793371278,5439393586742556),(-2152720621883098,-1883630544147711)]),((369,2921,0,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(2652839157010665,3537118876014220),(13598483966856391,16318180760227669),(-7360046962418984,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4990872533805354),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2921,1,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(2652839157010665,3537118876014220),(10878787173485113,13598483966856391),(-6975591595764964,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6584473063390255),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L2785S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S3O0.localLedger at h
  simp at h
theorem linksP369L2785S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S4O0.localLedger at h
  simp at h
theorem linksP369L2785S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L2785S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L2785S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L2785S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L2785S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L2785S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L2785S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S11O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L2785S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S12O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L2785S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2785S13O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2785S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L2797S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2797S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2797S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L2797S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2797S15O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2797S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L2874S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2874S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2874S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L2921S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2921S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2921S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L2921S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2921S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2921S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0020
