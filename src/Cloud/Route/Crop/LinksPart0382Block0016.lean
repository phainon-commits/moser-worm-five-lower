import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0016
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,9659,3,0),[(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(10763603109415485,11724922030323602),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,9659,4,0),[(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(10763603109415485,12469568809991251),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,9678,1,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8381254390883903),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]),((382,9736,0,0),[(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,5439393586742556),(8610882487532388,12495129079748385),(0,2719696793371278),(0,4305441243766194)]),((382,9736,1,0),[(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(137967954728480,5439393586742556),(8610882487532388,12136696592605222),(0,2719696793371278),(0,4305441243766194)]),((382,9736,2,0),[(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(9149062643003162,9687242798473936),(605350803481049,5439393586742556),(8610882487532388,11770824879453583),(0,2719696793371278),(0,4305441243766194)]),((382,9741,0,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(11301783264886259,11839963420357033),(0,5439393586742556),(8610882487532388,12899676265348001),(0,2719696793371278),(0,4305441243766194)]),((382,9741,1,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(0,5439393586742556),(8610882487532388,12524867248807838),(0,2719696793371278),(0,4305441243766194)]),((382,9750,1,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(12916323731298582,13433907664665496),(1248011588003058,5439393586742556),(9131993640127458,12916323731298582),(0,2719696793371278),(830710928834669,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L9659S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9659S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9659S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L9659S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9659S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9659S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L9678S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9678S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9678S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L9733S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9733S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9733S0O0.localLedger at h
  simp at h
theorem linksP382L9733S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9733S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9733S1O0.localLedger at h
  simp at h
theorem linksP382L9733S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9733S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9733S7O0.localLedger at h
  simp at h
theorem linksP382L9733S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9733S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9733S8O0.localLedger at h
  simp at h
theorem linksP382L9733S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9733S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9733S9O0.localLedger at h
  simp at h
theorem linksP382L9733S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9733S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9733S10O0.localLedger at h
  simp at h
theorem linksP382L9736S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9736S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9736S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L9736S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9736S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9736S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L9736S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9736S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9736S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L9741S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9741S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9741S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L9741S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9741S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9741S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L9750S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S0O0.localLedger at h
  simp at h
theorem linksP382L9750S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0016
