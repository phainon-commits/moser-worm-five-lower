import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0009
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,1431,1,0),[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-12684886268463805,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1431,7,0),[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-10587642788230508,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1434,7,0),[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-10587745830589982,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1434,8,0),[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10535411120616176,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1434,9,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4445256034629866),(8159090380113834,9518938776799473),(-10336644570918194,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1434,10,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4445257475781747),(9518938776799473,10878787173485113),(-10332328321035322,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1434,11,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-11738260611555963,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1434,18,0),[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10586837184329164,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1458,0,0),[(61310060517579817,66026219018932111),(208247873825337209,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12291727785601883,-10763603109415486),(4079545190056917,4419507289228326),(-3229080932824647,-2152720621883098)]),((369,1458,3,0),[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4498709078463141),(8159090380113834,10878787173485113),(-10041877129835361,-8610882487532389),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]),((369,1458,4,0),[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-11803799155061279,-10763603109415486),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]),((369,1458,9,0),[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10306708964051077,-8610882487532389),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]),((369,1458,10,0),[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-4495892347112199),(8159090380113834,10878787173485113),(-9534903677190533,-8610882487532389),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]),((369,1469,0,0),[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7357240319131207,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]),((369,1469,1,0),[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-7479735346691923,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((369,1471,0,0),[(56593902016227524,61310060517579817),(208247873825337209,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7823572568162704,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2421810699618486,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L1431S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1431S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1431S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L1431S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1431S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1431S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L1434S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1434S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1434S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L1434S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1434S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1434S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L1434S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1434S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1434S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L1434S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1434S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1434S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L1434S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1434S11O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1434S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L1434S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1434S18O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1434S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L1458S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1458S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1458S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L1458S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1458S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1458S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L1458S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1458S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1458S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L1458S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1458S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1458S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L1458S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1458S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1458S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L1469S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1469S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1469S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L1469S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1469S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1469S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L1471S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1471S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1471S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0009
