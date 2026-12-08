import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0010
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,2260,10,0),[(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-14402028822450793,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2261,0,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1130615355796466),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]),((898,2261,1,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1130615355796466),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]),((898,2261,2,0),[(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6450377483765374,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2261,5,0),[(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-911800942285251),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2261,6,0),[(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-911801662861192),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2261,7,0),[(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-3639696088418195),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2261,8,0),[(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-3639696088418195),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2261,9,0),[(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6369142634550776,-4305441243766195),(-21757574346970227,-10878787173485114),(-12246941829179490,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2261,10,0),[(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-5182104741470732,-4305441243766195),(-21757574346970227,-10878787173485114),(-9768799024557945,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2261,11,0),[(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-5428087750238006,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-4181142614626708),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2261,12,0),[(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-15989947610745803,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2261,13,0),[(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-14512729463019381,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2261,15,0),[(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-10878787173485114,-6232708065423422),(-6363732550390408,-4305441243766195),(-15612527947573646,-10878787173485114),(-13229238877439868,-8610882487532389),(-9843642365181379,0),(2152720621883097,3918356495505730)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L2260S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2260S9O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2260S9O0.localLedger at h
  simp at h
theorem linksP898L2260S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2260S10O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2260S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L2261S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L2261S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L2261S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L2261S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L2261S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L2261S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L2261S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L2261S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S9O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L2261S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S10O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L2261S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S11O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L2261S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S12O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L2261S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S13O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L2261S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S14O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S14O0.localLedger at h
  simp at h
theorem linksP898L2261S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S15O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0010
