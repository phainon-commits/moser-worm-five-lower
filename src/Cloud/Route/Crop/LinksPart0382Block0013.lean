import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0013
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,7165,0,0),[(0,9432317002704587),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(4305441243766194,5215314645410932),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,1614540466412322)]),((382,7554,0,0),[(9432317002704587,10021836815373623),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(4398265836405852,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]),((382,7584,1,0),[(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(4389433737104624,6458161865649291),(0,1359848396685639),(0,1076360310941548)]),((382,7584,2,0),[(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(4430975660643429,6458161865649291),(0,1359848396685639),(0,1076360310941548)]),((382,7733,2,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,8105687416308416),(0,2719696793371278),(5015706463014586,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,7951,0,0),[(11790396253380733,12969435878718806),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10198862975142293,10878787173485113),(7534522176590839,8262313964437078),(4079545190056917,5439393586742556),(6581389718941372,8610882487532388),(1359848396685639,2039772595028458),(2152720621883097,2690900777353871)]),((382,7951,1,0),[(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(10198862975142293,10878787173485113),(7534522176590839,7812513889205703),(2719696793371278,5439393586742556),(7291449574046757,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]),((382,8000,0,0),[(9432317002704587,10611356628042660),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11788298846007781),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]),((382,8010,0,0),[(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(0,679924198342819),(2152720621883097,4305441243766194)]),((382,8015,3,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12849942834518963),(0,2719696793371278),(0,4305441243766194)]),((382,8058,0,0),[(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12378143575827807,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(65450633240590,4305441243766194)]),((382,8064,0,0),[(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,14597114670245317),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)]),((382,8064,1,0),[(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,14597114670245317),(0,2719696793371278),(8610882487532388,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)]),((382,8064,3,0),[(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10429944743678503),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((382,8064,7,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8970690554145735,10878787173485113),(12916323731298582,13932475598965801),(5439393586742556,7090059407349855),(12916323731298582,14796077216599082),(0,2719696793371278),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L7165S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L7165S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L7165S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L7554S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L7554S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L7554S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L7584S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L7584S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L7584S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L7584S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L7584S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L7584S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L7733S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L7733S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L7733S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L7951S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L7951S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L7951S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L7951S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L7951S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L7951S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L8000S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8000S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8000S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L8010S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8010S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8010S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L8015S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8015S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8015S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L8058S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8058S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8058S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L8064S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8064S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8064S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L8064S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8064S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8064S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L8064S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8064S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8064S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L8064S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8064S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8064S6O0.localLedger at h
  simp at h
theorem linksP382L8064S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8064S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8064S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0013
