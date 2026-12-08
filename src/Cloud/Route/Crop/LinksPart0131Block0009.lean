import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0009
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,2385,26,0),[(56593902016227524,58951981266903670),(49519664264199081,56593902016227522),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12130509727581125,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2478,0,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5799369547550012),(-4079545190056918,-2719696793371279),(2152720621883097,2690900777353871)]),((131,2478,1,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4449624165980445),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((131,2499,0,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-11118475951413175,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]),((131,2499,1,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-11149712197852677,-8610882487532389),(-2719696793371279,0),(0,1885767412098905)]),((131,2499,3,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12001909980653516,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]),((131,2504,0,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-5474520222684165),(-2719696793371279,0),(0,2152720621883097)]),((131,2504,1,0),[(56593902016227524,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-6087838434337989),(-2719696793371279,0),(0,2152720621883097)]),((131,2504,2,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4651029464772096),(-2719696793371279,0),(0,2152720621883097)]),((131,2504,3,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5054992983860005),(-2719696793371279,0),(0,2152720621883097)]),((131,2504,4,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5360602931117724),(-2719696793371279,0),(0,2152720621883097)]),((131,2504,5,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-8507123154997475,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5836330049259886),(-2719696793371279,0),(0,2041535754282575)]),((131,2504,6,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4615789698407847),(-2719696793371279,0),(0,2152720621883097)]),((131,2504,7,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5329210319699161),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L2385S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S25O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S25O0.localLedger at h
  simp at h
theorem linksP131L2385S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S26O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L2385S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S27O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S27O0.localLedger at h
  simp at h
theorem linksP131L2478S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2478S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2478S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L2478S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2478S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2478S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L2499S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2499S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2499S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L2499S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2499S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2499S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L2499S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2499S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2499S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L2504S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2504S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2504S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L2504S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2504S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2504S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L2504S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2504S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2504S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP131L2504S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2504S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2504S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP131L2504S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2504S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2504S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP131L2504S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2504S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2504S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP131L2504S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2504S6O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2504S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP131L2504S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2504S7O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2504S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0009
