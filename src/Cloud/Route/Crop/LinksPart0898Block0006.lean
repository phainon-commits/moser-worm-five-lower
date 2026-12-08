import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0006
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,1748,0,0),[(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6114455788999660,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4629381201795281),(-5779355685913967,-5439393586742557),(0,538180155470774)]),((898,1759,4,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4379427819596517),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((898,2118,6,0),[(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2118,7,0),[(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-16062853322665557,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2118,8,0),[(56593902016227524,75458536021636699),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-14926391213688854,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2118,9,0),[(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-2071937573783116),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2118,10,0),[(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-14206590613021423,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2118,11,0),[(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-10878787173485114,-5772096468782596),(-6458161865649292,-4305441243766195),(-16039179520720336,-10878787173485114),(-12705286493911882,-8610882487532389),(-10477829897220468,0),(2152720621883097,4042466333748836)]),((898,2118,12,0),[(56593902016227524,75458536021636699),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-10878787173485114,-3639992965705631),(-6458161865649292,-4305441243766195),(-18114552080011241,-10878787173485114),(-13215671153058466,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2118,13,0),[(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2122,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4205809370217773)]),((898,2122,4,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6002676446248324,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,-1001470853457930),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2122,5,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8540869167437317,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2122,6,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5171077767855108,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-1855934847591262),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L1748S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1748S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1748S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L1759S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1759S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1759S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L2118S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2118S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2118S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L2118S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2118S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2118S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L2118S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2118S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2118S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L2118S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2118S9O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2118S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L2118S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2118S10O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2118S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L2118S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2118S11O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2118S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L2118S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2118S12O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2118S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L2118S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2118S13O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2118S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L2122S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L2122S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S2O0.localLedger at h
  simp at h
theorem linksP898L2122S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L2122S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L2122S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L2122S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S7O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0006
