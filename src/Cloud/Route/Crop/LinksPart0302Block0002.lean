import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0302Block0002
import Cloud.Route.Crop.Target0302
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0302Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((302,462,3,0),[(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(126355152873327,4305441243766194)]),((302,463,3,0),[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(288309639505153,2152720621883097)]),((302,484,0,0),[(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(8072702332061613,8610882487532388),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(56576740534819,2152720621883097)]),((302,484,1,0),[(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(8072702332061613,8610882487532388),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(94607297516157,2152720621883097)]),((302,548,3,0),[(0,4716158501352293),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-6799241983428197,-5439393586742557),(8610882487532388,10152692341978469),(0,1359848396685639),(9758164764829827,11955419862132126),(-5439393586742557,-2719696793371279),(2949211399309154,4305441243766194)]),((302,549,4,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-6799241983428197,-5439393586742557),(8610882487532388,10351623903566798),(0,1359848396685639),(9383798181917057,11773304381264428),(-5439393586742557,-2719696793371279),(2835201153446404,4305441243766194)]),((302,576,9,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2290673444516829,4305441243766194)]),((302,579,6,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(14148475504056880,21222713256085320),(-2719696793371279,0),(9687242798473936,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2334962924116301,4305441243766194)]),((302,602,2,0),[(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2198312902782774,4305441243766194)]),((302,602,3,0),[(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-1359848396685640,0),(2524616349896306,4305441243766194)]),((302,610,4,0),[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3061180253532810,4305441243766194)]),((302,635,2,0),[(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2309050292724322,4305441243766194)]),((302,635,3,0),[(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3069396980980955,4305441243766194)]),((302,635,4,0),[(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(9687242798473936,10289010898379422),(1359848396685639,2039772595028458),(11839963420357033,12900278666834158),(-2719696793371279,-1359848396685640),(3813737515873943,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0302.rows batchQueries = true := by native_decide
theorem linksP302L462S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L462S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L462S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP302L463S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L463S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L463S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP302L484S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L484S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L484S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP302L484S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L484S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L484S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP302L548S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L548S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L548S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP302L548S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L548S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L548S4O0.localLedger at h
  simp at h
theorem linksP302L549S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L549S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L549S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP302L576S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L576S9O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L576S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP302L579S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L579S6O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L579S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP302L602S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L602S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L602S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP302L602S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L602S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L602S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP302L610S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L610S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L610S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP302L635S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L635S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L635S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP302L635S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L635S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L635S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP302L635S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L635S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L635S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP302L635S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L635S5O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L635S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0302Block0002
