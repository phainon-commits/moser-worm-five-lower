import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0004
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,1216,17,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4560373805712979),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,1216,18,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6432777416421611,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5313160211203152),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,1216,20,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-5839976163518206,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5365704608775609),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,1216,22,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5026287400123115),(-5439393586742557,0),(0,2152720621883097)]),((898,1231,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-11250798193648784,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((898,1231,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-11722344530184865,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((898,1231,2,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11835704095973453,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,1231,3,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12857848993736805,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((898,1231,4,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11620078951574357,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((898,1231,5,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12866015280869123,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((898,1234,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-6019250413452987),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((898,1333,0,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(220185650031885203,221069929750888758),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4838421723251191),(-10878787173485114,-5439393586742557),(0,538180155470774)]),((898,1333,3,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(-10154379930830838,-5439393586742557),(-7977771495948227,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]),((898,1333,4,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4529373187605982),(-5439393586742557,0),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L1216S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1216S17O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1216S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L1216S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1216S18O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1216S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L1216S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1216S20O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1216S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L1216S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1216S22O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1216S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L1223S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1223S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1223S0O0.localLedger at h
  simp at h
theorem linksP898L1231S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1231S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1231S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L1231S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1231S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1231S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L1231S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1231S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1231S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L1231S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1231S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1231S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L1231S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1231S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1231S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L1231S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1231S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1231S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L1234S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1234S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1234S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L1333S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1333S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1333S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L1333S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1333S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1333S1O0.localLedger at h
  simp at h
theorem linksP898L1333S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1333S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1333S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L1333S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1333S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1333S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0004
