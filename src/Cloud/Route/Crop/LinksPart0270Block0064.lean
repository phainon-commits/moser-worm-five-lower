import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0064
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0064
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,19874,0,0),[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-10878787173485114,-9518938776799475),(10763603109415485,12423769003220744),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,19874,1,0),[(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-10878787173485114,-9518938776799475),(10763603109415485,12682157447377588),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,19885,1,0),[(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(11839963420357033,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12743100878111106),(-6119317785085377,-5439393586742557),(3229080932824645,4305441243766194)]),((270,19988,0,0),[(11790396253380733,12379916066049769),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(8610882487532388,10219192854364192),(-8159090380113836,-5439393586742557),(7343876517740932,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((270,20104,0,0),[(9432317002704587,10611356628042660),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-6119317785085377,-5439393586742557),(10763603109415485,11301783264886259),(-6799241983428197,-5439393586742557),(9139907005104703,10763603109415485),(-5779355685913967,-5439393586742557),(2152720621883097,3229080932824645)]),((270,20104,1,0),[(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-6119317785085377,-5439393586742557),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(8843916026075106,10763603109415485),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]),((270,20148,1,0),[(9432317002704587,10611356628042660),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(8982527455118345,10763603109415485),(-5779355685913967,-5439393586742557),(1076360310941548,2152720621883097)]),((270,20154,4,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(10763603109415485,12887242727496756),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,20194,1,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(12916323731298582,14035125965128471),(-16049682635627305,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,20194,2,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(12916323731298582,14035125965128471),(-13991652898069449,-10878787173485114),(12916323731298582,14798904756589131),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,20194,3,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(12916323731298582,14035125965128471),(-14549083239787456,-10878787173485114),(10204044906945538,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,20194,4,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(12916323731298582,14035125965128471),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,20194,5,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(12916323731298582,14035125965128471),(-10878787173485114,-8059970475771052),(12916323731298582,14718252853310299),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,20211,0,0),[(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10156530850012870),(-16318180760227671,-10878787173485114),(5926345836883946,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((270,20211,1,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10142584823262769),(-21757574346970227,-16318180760227671),(5696578669078967,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((270,20211,2,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9928567283786660),(-16318180760227671,-10878787173485114),(5640561816049822,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L19874S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19874S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19874S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L19874S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19874S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19874S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L19885S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19885S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19885S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L19988S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19988S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19988S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L20104S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20104S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20104S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L20104S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20104S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20104S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L20148S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20148S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20148S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L20154S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20154S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20154S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L20194S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20194S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20194S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L20194S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20194S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20194S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L20194S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20194S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20194S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L20194S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20194S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20194S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L20194S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20194S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20194S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L20211S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20211S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20211S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L20211S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20211S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20211S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L20211S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20211S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20211S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0064
