import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0015
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,8407,0,0),[(9432317002704587,9727076909039105),(132641957850533254,134410517288540364),(10611356628042660,10832426557793548),(15638256561884849,16318180760227669),(7534522176590839,8298186396476979),(8159090380113834,9518938776799473),(8105317040275061,8610882487532388),(0,339962099171409),(1076360310941548,1614540466412322)]),((382,8528,2,0),[(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(6523306254115220,8610882487532388),(0,2719696793371278),(0,2152720621883097)]),((382,9051,0,0),[(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7265432098855452,7534522176590839),(8159090380113834,9518938776799473),(6645388391662099,8610882487532388),(0,1359848396685639),(2152720621883097,2690900777353871)]),((382,9143,4,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,13091256511192580),(13992684042240130,15054985196008940),(2858275436209229,5439393586742556),(12916323731298582,14910665364366016),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,9143,6,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(13992684042240130,15069044353181679),(5439393586742556,8159090380113834),(12916323731298582,17047018103763398),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,9326,0,0),[(11790396253380733,12969435878718806),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7265432098855452,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,10615619149115734),(1359848396685639,2719696793371278),(2152720621883097,2421810699618484)]),((382,9389,0,0),[(9432317002704587,10611356628042660),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(10763603109415485,11601638692684111),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]),((382,9518,1,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8357159052013560),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,9518,2,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8357159052013560),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,9518,5,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8357159052013560),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,9518,6,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8357159052013560),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,9519,2,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,8494804188720750),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,9519,3,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,8494804188720750),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,9607,3,0),[(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(11839963420357033,12621152047113198),(8159090380113834,10697375695311167),(10763603109415485,12916323731298582),(0,1359848396685639),(3353506383329637,4305441243766194)]),((382,9607,4,0),[(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(11839963420357033,12459790594480304),(8159090380113834,10329166433808938),(11171121950193225,12916323731298582),(0,1359848396685639),(3527609059740317,4305441243766194)]),((382,9659,0,0),[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(14958332363542030,15638256561884849),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8752292633528060,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L8407S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8407S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8407S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L8528S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8528S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8528S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L9051S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9051S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9051S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L9143S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9143S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9143S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L9143S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9143S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9143S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L9326S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9326S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9326S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L9389S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9389S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9389S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L9518S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9518S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9518S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L9518S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9518S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9518S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L9518S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9518S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9518S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L9518S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9518S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9518S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L9519S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9519S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9519S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L9519S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9519S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9519S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L9607S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9607S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9607S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L9607S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9607S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9607S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP382L9659S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9659S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9659S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0015
