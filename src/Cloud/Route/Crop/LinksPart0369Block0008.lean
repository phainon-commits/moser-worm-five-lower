import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0008
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,1406,1,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(10878787173485113,13598483966856391),(-5657159562260520,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,1406,2,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(13598483966856391,16318180760227669),(-8145071935481727,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,1406,4,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(13598483966856391,16318180760227669),(-5903069072281875,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,1406,8,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(16318180760227669,19037877553598947),(-6149052801625090,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,1427,2,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10535916964926322,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1427,3,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12726059977697077,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1427,4,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10535925611837607,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1427,6,0),[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12273486405671182,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1427,8,0),[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12174206173181665,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1427,9,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12726116182620426,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1427,10,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10535981816760956,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1427,11,0),[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-11826344535083866,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1427,13,0),[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12902544878166650,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1430,0,0),[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6717901389694346),(10198862975142293,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1430,1,0),[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6652131541312168),(10198862975142293,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1430,2,0),[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6467592042981034),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L1406S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1406S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1406S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L1406S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1406S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1406S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L1406S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1406S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1406S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L1406S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1406S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1406S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L1427S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1427S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1427S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L1427S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1427S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1427S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L1427S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1427S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1427S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L1427S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1427S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1427S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L1427S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1427S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1427S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L1427S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1427S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1427S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L1427S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1427S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1427S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L1427S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1427S11O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1427S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L1427S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1427S13O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1427S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L1430S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1430S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1430S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L1430S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1430S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1430S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L1430S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1430S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1430S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0008
