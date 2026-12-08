import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0006
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,2241,0,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-7692514936702461,-4305499610417364),(-8159090380113836,-5439393586742557),(2152720621883097,4106957880412782)]),((131,2241,1,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-8038883541451794,-4628123076203379),(-8159090380113836,-5439393586742557),(2152720621883097,3601883865946793)]),((131,2241,2,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-5973738116482692,-4305441243766195),(-21448783777511673,-16318180760227671),(-8431976451903141,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,3574769313886261)]),((131,2241,3,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6288281764249234,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((131,2241,4,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6288281764249234,-4305441243766195),(-13598483966856393,-10878787173485114),(-7740854773662805,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((131,2241,5,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6395621638631893,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((131,2241,6,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6398654542764950,-4305441243766195),(-16318180760227671,-10878787173485114),(-8539928815835122,-4477796523521454),(-8159090380113836,-5439393586742557),(2152720621883097,3927482589790634)]),((131,2241,7,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6137171224944176,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((131,2241,8,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6171678165577059,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5004573564735726),(-8159090380113836,-5439393586742557),(2152720621883097,3737960308831778)]),((131,2241,9,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6137171224944176,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5088408251943213),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((131,2241,10,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6223362195476704,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5601204678762246),(-8159090380113836,-5439393586742557),(2152720621883097,3986370937942190)]),((131,2241,12,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6395621638631893,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5678367553337761),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((131,2329,1,0),[(70742377520284405,75458536021636699),(0,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6025138239461827,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-3869417139362990),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((131,2333,0,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-11421395268109519,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2333,1,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-11478237180590398,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1817077790006310)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L2241S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L2241S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L2241S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L2241S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L2241S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L2241S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L2241S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S6O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L2241S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S7O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L2241S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S8O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP131L2241S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S9O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP131L2241S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S10O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP131L2241S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S11O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S11O0.localLedger at h
  simp at h
theorem linksP131L2241S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2241S12O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2241S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP131L2329S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2329S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2329S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP131L2333S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2333S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2333S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP131L2333S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2333S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2333S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0006
