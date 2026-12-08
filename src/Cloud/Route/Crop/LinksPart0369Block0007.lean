import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0007
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,1246,1,0),[(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-8303806168235997,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1246,2,0),[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-8336296216811759,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1246,3,0),[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-8432669645957785,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1246,8,0),[(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5814130545688682,-5381801554707744),(6799241983428195,8159090380113834),(-7482164408186941,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((369,1246,9,0),[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-5742905937437833,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6489302275488722),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((369,1246,11,0),[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-8478485305398981,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1246,12,0),[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-8574859455120948,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1246,19,0),[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-8056560710421178,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((369,1246,20,0),[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-8476285387053003,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1246,21,0),[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-8572659536774970,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,1347,4,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-16140024844152357,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,1350,0,0),[(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-14489061425681683,-12916323731298583),(4079545190056917,4759469388399736),(-4305441243766195,-2152720621883098)]),((369,1350,1,0),[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-16382965581299350,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,1350,2,0),[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-16382965581299350,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,1350,5,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-14489247334274301,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,1350,6,0),[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-16382995845488846,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L1246S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L1246S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L1246S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L1246S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L1246S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L1246S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S11O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L1246S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S12O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L1246S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S19O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L1246S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S20O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L1246S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1246S21O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1246S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L1347S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1347S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1347S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L1350S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1350S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1350S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L1350S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1350S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1350S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L1350S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1350S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1350S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L1350S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1350S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1350S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L1350S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1350S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1350S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0007
