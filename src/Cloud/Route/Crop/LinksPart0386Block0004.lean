import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0386Block0004
import Cloud.Route.Crop.Target0386
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0386Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((386,1317,8,0),[(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-2382531744820439),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((386,1323,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16790436864065024),(-4843621399236970,-4305441243766195),(-21282390543087111,-16318180760227671),(-9302481907621196,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,3994810323355912)]),((386,1323,1,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16873099894793454),(-5381801554707744,-4843621399236970),(-21200592203487136,-16318180760227671),(-9729578076123101,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,3550137145940336)]),((386,1323,2,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-10256414204564484,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((386,1323,3,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-10263268322909372,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4231544739928419)]),((386,1323,4,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12321134489728762,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((386,1323,5,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12158499779409218,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((386,1393,0,0),[(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1173186982354073),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]),((386,1393,1,0),[(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1173186982354073),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]),((386,1393,3,0),[(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6401550537469334,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1806608542168538),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((386,1393,4,0),[(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-286824532492031),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((386,1393,5,0),[(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-3068821961380532),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((386,1393,6,0),[(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-11743869574675874),(-6231709347170057,-4305441243766195),(-20886924055488155,-10878787173485114),(-11324533288475915,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((386,1393,7,0),[(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-11164987687212776),(-6458161865649292,-4305441243766195),(-21466076158928895,-10878787173485114),(-14947063816842395,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((386,1393,8,0),[(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6383986498922589,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-3828984902772368),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((386,1393,9,0),[(66026219018932111,75458536021636699),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-2831124134775738),(-5439393586742557,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0386.rows batchQueries = true := by native_decide
theorem linksP386L1317S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1317S8O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1317S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP386L1323S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1323S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1323S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP386L1323S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1323S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1323S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP386L1323S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1323S2O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1323S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP386L1323S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1323S3O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1323S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP386L1323S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1323S4O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1323S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP386L1323S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1323S5O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1323S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP386L1393S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1393S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1393S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP386L1393S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1393S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1393S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP386L1393S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1393S3O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1393S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP386L1393S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1393S4O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1393S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP386L1393S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1393S5O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1393S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP386L1393S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1393S6O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1393S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP386L1393S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1393S7O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1393S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP386L1393S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1393S8O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1393S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP386L1393S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1393S9O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1393S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0386Block0004
