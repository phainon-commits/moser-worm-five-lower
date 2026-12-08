import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0067
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0067
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,21414,3,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8704429097264307,10763603109415485),(-5439393586742557,-4079545190056918),(255426877041885,2152720621883097)]),((270,21418,1,0),[(9432317002704587,10611356628042660),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,7377518046669420),(-21757574346970227,-19037877553598949),(5582927270034526,8610882487532388),(-4079545190056918,-3399620991714099),(0,2152720621883097)]),((270,21431,3,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12359722051912012),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((270,21432,4,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8572867783221740),(-21757574346970227,-16318180760227671),(4919166580826332,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((270,21433,0,0),[(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10838218027465820),(-19037877553598949,-16318180760227671),(5974255490007884,8610882487532388),(-4079545190056918,-3399620991714099),(0,2152720621883097)]),((270,21433,1,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,11455172265314797),(-16318180760227671,-10878787173485114),(5556369723175907,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((270,21433,2,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12122032872218503),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((270,21433,8,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12511654047789103),(-21757574346970227,-16318180760227671),(8620579277962072,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((270,21607,0,0),[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10067250049847996),(-17678029156913310,-16318180760227671),(6692341119937212,8610882487532388),(-5439393586742557,-5099431487571148),(2152720621883097,3229080932824645)]),((270,21607,1,0),[(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10055760466478649),(-16318180760227671,-13598483966856393),(6535285108548085,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((270,21607,2,0),[(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9685825425599211),(-19037877553598949,-16318180760227671),(7286205942928617,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((270,21607,3,0),[(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9507660142036673),(-16318180760227671,-13598483966856393),(7480223897179499,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((270,21664,0,0),[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11822433248879487),(-18739975246887496,-16318180760227671),(9720488010635215,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((270,21721,0,0),[(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(8885515595689143,10763603109415485),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-5269412537156853),(2152720621883097,3229080932824645)]),((270,21809,0,0),[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(8953602095719640,10763603109415485),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(2152720621883097,2421810699618484)]),((270,21906,8,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6650886386087193),(-21757574346970227,-16318180760227671),(320010657426199,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L21414S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21414S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21414S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L21418S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21418S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21418S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L21431S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21431S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21431S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L21432S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21432S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21432S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L21433S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21433S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21433S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L21433S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21433S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21433S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L21433S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21433S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21433S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L21433S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21433S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21433S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L21607S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21607S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21607S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L21607S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21607S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21607S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L21607S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21607S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21607S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L21607S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21607S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21607S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L21664S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21664S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21664S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L21721S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21721S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21721S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L21809S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21809S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21809S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L21906S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21906S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21906S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0067
