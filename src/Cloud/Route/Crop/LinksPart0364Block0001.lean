import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0364Block0001
import Cloud.Route.Crop.Target0364
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0364Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((364,863,2,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(5031317020186963,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]),((364,863,4,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4834773447265051,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]),((364,905,1,0),[(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(8842797190035550,10611356628042660),(0,5439393586742556),(6458161865649291,6772844584572327),(0,5439393586742556),(5778797104452183,8610882487532388),(-10878787173485114,-5439393586742557),(-538180155470775,0)]),((364,907,0,0),[(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4781637456845542,8610882487532388),(-10878787173485114,-5439393586742557),(-1614540466412324,-1076360310941549)]),((364,907,1,0),[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4448665799979741,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]),((364,907,5,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8325211597120904),(5439393586742556,10878787173485113),(5081348048879377,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]),((364,1042,0,0),[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(5792125597621379,8610882487532388),(-2719696793371279,-1359848396685640),(-269090077735388,0)]),((364,1042,2,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(4712777778831018,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((364,1042,3,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4939696509943678,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((364,1042,4,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4424119380570721,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((364,1043,2,0),[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(5649983346470281,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]),((364,1043,4,0),[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(5837779127475989,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]),((364,1043,5,0),[(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(7090898157744455,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0364.rows batchQueries = true := by native_decide
theorem linksP364L863S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L863S2O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L863S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP364L863S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L863S4O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L863S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP364L905S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L905S1O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L905S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP364L907S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L907S0O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L907S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP364L907S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L907S1O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L907S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP364L907S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L907S5O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L907S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP364L1042S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L1042S0O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L1042S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP364L1042S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L1042S2O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L1042S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP364L1042S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L1042S3O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L1042S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP364L1042S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L1042S4O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L1042S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP364L1043S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L1043S2O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L1043S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP364L1043S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L1043S4O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L1043S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP364L1043S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L1043S5O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L1043S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0364Block0001
