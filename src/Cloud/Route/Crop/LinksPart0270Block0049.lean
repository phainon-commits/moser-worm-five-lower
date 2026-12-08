import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0049
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0049
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,10155,1,0),[(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-8839014578456656,-8499052479285246),(9687242798473936,10725682800553026),(-11218749272656524,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((270,10353,1,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2891762041310535,4305441243766194)]),((270,10353,3,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2404079847741541,4305441243766194)]),((270,10353,4,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2259819823901669,4305441243766194)]),((270,10353,5,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2922127111438118,4305441243766194)]),((270,10353,7,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2444824093714347,4305441243766194)]),((270,10353,13,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(3107160924864352,4305441243766194)]),((270,10355,1,0),[(0,1179039625338073),(119819901924981706,120262041784483484),(0,1768559438007110),(-8159090380113836,-6799241983428197),(9687242798473936,10410593676799617),(-9518938776799475,-8159090380113836),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3453707511870959,4305441243766194)]),((270,10359,7,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10294514657412038),(-2719696793371279,-1429666620844853),(10763603109415485,11577900759480196),(-1359848396685640,0),(2609314287080367,3229080932824645)]),((270,10386,1,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-3343315998380793),(9687242798473936,10008886280981036),(-6330740260384203,-5439393586742557),(10763603109415485,11374118280661234),(-1359848396685640,0),(2800579641239001,3229080932824645)]),((270,10685,12,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-5439393586742557,-2724540865130478),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,10685,13,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-5439393586742557,-2724548791465822),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,10685,14,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-5439393586742557,-2724604996389171),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((270,10687,5,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(8072702332061613,8610882487532388),(-10878787173485114,-9518938776799475),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(299815796121129,2152720621883097)]),((270,10687,6,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(8072702332061613,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(299641416743558,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L10155S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10155S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10155S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L10353S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10353S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10353S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L10353S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10353S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10353S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L10353S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10353S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10353S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L10353S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10353S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10353S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L10353S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10353S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10353S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L10353S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10353S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10353S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L10355S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10355S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10355S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L10356S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10356S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10356S8O0.localLedger at h
  simp at h
theorem linksP270L10359S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10359S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10359S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L10386S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10386S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10386S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L10685S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10685S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10685S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L10685S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10685S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10685S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L10685S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10685S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10685S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L10687S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10687S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10687S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L10687S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10687S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10687S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0049
