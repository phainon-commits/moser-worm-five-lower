import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0010
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,2504,8,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-6241534400117128),(-2719696793371279,0),(0,2152720621883097)]),((131,2509,0,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-10222730882231455,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]),((131,2509,1,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-10575940634958749,-8610882487532389),(-2719696793371279,0),(0,1890242909264601)]),((131,2509,2,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-10509966143009503,-8610882487532389),(-2719696793371279,0),(0,1564585818769589)]),((131,2552,0,0),[(56593902016227524,66026219018932111),(0,14148475504056880),(221069929750888758,222838489188895868),(-10878787173485114,-7986607918705097),(-5141425347332560,-4305441243766195),(-14284770220248813,-10878787173485114),(-6844175838062352,-3339402550448594),(-2719696793371279,0),(2152720621883097,3229080932824645)]),((131,2552,1,0),[(56593902016227524,66026219018932111),(0,14148475504056880),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1862915066725716),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2552,2,0),[(56593902016227524,66026219018932111),(0,14148475504056880),(219301370312881648,222838489188895868),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1862915066725716),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2552,3,0),[(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-3548298956716427),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2811,0,0),[(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-2201936679186942),(-2719696793371279,0),(2152720621883097,3229080932824645)]),((131,2811,1,0),[(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21447111320754053,-10878787173485114),(-8610882487532389,-806187567855741),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2811,2,0),[(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-2083802577217401),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2811,3,0),[(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-2212333148854734),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2811,4,0),[(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-525848939403063),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2811,5,0),[(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-1760354051979652),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2811,6,0),[(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-2145555214731965),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2811,7,0),[(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-3380060327308554),(-2719696793371279,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L2504S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2504S8O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2504S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L2509S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2509S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2509S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L2509S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2509S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2509S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L2509S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2509S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2509S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L2552S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2552S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2552S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L2552S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2552S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2552S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L2552S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2552S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2552S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L2552S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2552S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2552S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L2811S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP131L2811S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP131L2811S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP131L2811S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP131L2811S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP131L2811S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP131L2811S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S6O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP131L2811S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S7O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0010
