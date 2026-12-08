import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0066
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0066
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,21006,1,0),[(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,11723541406821835),(-21757574346970227,-16318180760227671),(5103518729412966,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,21006,3,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,11567153369329439),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,21172,0,0),[(9432317002704587,10611356628042660),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(6845935484508758,8610882487532388),(-5439393586742557,-5099431487571148),(0,1076360310941548)]),((270,21172,1,0),[(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9150683218293076),(-18291769085636240,-16318180760227671),(7691755449661300,8610882487532388),(-5439393586742557,-4079545190056918),(238422726000815,1076360310941548)]),((270,21236,0,0),[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10356719096041220),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]),((270,21236,1,0),[(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9596061839554284),(-16318180760227671,-13598483966856393),(7138735753274355,8610882487532388),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]),((270,21236,2,0),[(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10385319475690814),(-16318180760227671,-13598483966856393),(6584163936311833,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((270,21328,1,0),[(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12506661897674155),(-5439393586742557,-4079545190056918),(700461783579532,2152720621883097)]),((270,21328,3,0),[(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10492888493222514),(-5439393586742557,-4079545190056918),(583137608966977,2152720621883097)]),((270,21331,0,0),[(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9652005914413450),(-19037877553598949,-16318180760227671),(7467394763136986,8610882487532388),(-5439393586742557,-5099431487571148),(0,1076360310941548)]),((270,21344,0,0),[(11790396253380733,12969435878718806),(113187804032455044,116724922908469264),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8804528624598035,10763603109415485),(-5439393586742557,-5099431487571148),(0,1076360310941548)]),((270,21368,1,0),[(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8918438710405072,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((270,21410,0,0),[(11790396253380733,12969435878718806),(113187804032455044,116724922908469264),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10943482643140186,12916323731298582),(-5439393586742557,-5099431487571148),(1076360310941548,2152720621883097)]),((270,21414,0,0),[(9432317002704587,14148475504056880),(123799160660497704,127336279536511924),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(311024354873729,2152720621883097)]),((270,21414,1,0),[(9432317002704587,14148475504056880),(120262041784483484,123799160660497704),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(199844531304789,2152720621883097)]),((270,21414,2,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(72293942946372,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L21006S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21006S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21006S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L21006S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21006S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21006S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L21172S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21172S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21172S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L21172S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21172S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21172S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L21236S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21236S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21236S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L21236S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21236S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21236S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L21236S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21236S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21236S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L21328S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21328S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21328S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L21328S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21328S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21328S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L21331S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21331S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21331S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L21344S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21344S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21344S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L21368S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21368S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21368S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L21410S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21410S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21410S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L21414S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21414S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21414S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L21414S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21414S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21414S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L21414S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21414S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21414S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0066
