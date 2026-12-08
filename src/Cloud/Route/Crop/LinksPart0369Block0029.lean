import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0029
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0029
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,3917,9,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8447773638244076,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-2778631618670989),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((369,3990,1,0),[(70742377520284405,75458536021636699),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-8510398172646498,-6458161865649292),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]),((369,3991,1,0),[(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5015080282522396),(10878787173485113,12238635570170752),(-9843676232250577,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]),((369,3991,2,0),[(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6872021774702368),(10878787173485113,12238635570170752),(-11794307728774603,-10763603109415486),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]),((369,3991,6,0),[(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,12238635570170752),(-9919990988944266,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]),((369,4047,0,0),[(56593902016227524,66026219018932111),(211342852841849652,212227132560853208),(0,7074237752028440),(19037877553598947,21757574346970226),(-11162451259902642,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-9517771263632074),(6799241983428195,7479166181771014),(-4305441243766195,-2152720621883098)]),((369,4047,2,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,7074237752028440),(16318180760227669,21757574346970226),(-11016703246745887,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-8630038278331431),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]),((369,4047,3,0),[(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4319757646549649),(13598483966856391,14958332363542030),(-12016108208982749,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]),((369,4125,0,0),[(66026219018932111,75458536021636699),(211342852841849652,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11402442679725663,-8610882487532389),(6799241983428195,7479166181771014),(-1076360310941549,0)]),((369,4125,1,0),[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-10949302735010630,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]),((369,4128,2,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-11738823381365399,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((369,4128,4,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-11257773368751655,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L3917S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3917S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3917S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L3990S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3990S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3990S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L3990S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3990S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3990S2O0.localLedger at h
  simp at h
theorem linksP369L3990S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3990S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3990S3O0.localLedger at h
  simp at h
theorem linksP369L3991S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3991S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3991S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L3991S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3991S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3991S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L3991S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3991S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3991S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L3991S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3991S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3991S9O0.localLedger at h
  simp at h
theorem linksP369L4047S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4047S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4047S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L4047S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4047S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4047S1O0.localLedger at h
  simp at h
theorem linksP369L4047S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4047S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4047S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L4047S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4047S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4047S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L4125S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4125S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4125S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L4125S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4125S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4125S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L4128S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4128S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4128S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L4128S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4128S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4128S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0029
