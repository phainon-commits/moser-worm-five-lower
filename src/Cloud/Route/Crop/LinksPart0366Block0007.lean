import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0007
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,8465,19,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(8610882487532388,14715805056840831),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((366,8465,21,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((366,8465,23,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(8610882487532388,14904753759351145),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((366,8465,25,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17220134311711699),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((366,8465,26,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(6215881176063685,10878787173485113),(8610882487532388,11158893055909049),(10878787173485113,16318180760227669),(8610882487532388,14304339621637633),(-2719696793371279,0),(0,4305441243766194)]),((366,8471,2,0),[(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(6747591280165794,8610882487532388),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]),((366,8603,0,0),[(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6478128304381260,8610882487532388),(-2719696793371279,-1359848396685640),(538180155470774,1076360310941548)]),((366,8603,1,0),[(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6972343960001674,8610882487532388),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((366,8772,0,0),[(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12463393474182201),(2719696793371278,5439393586742556),(5248081395147798,8610882487532388),(-2039772595028460,-1359848396685640),(0,4305441243766194)]),((366,8772,1,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(4670549146421030,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]),((366,8772,2,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(4616637095713733,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]),((366,8772,3,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12716585124657029),(0,5439393586742556),(4462929600719549,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]),((366,8772,4,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12716585124657029),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]),((366,8772,6,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(12916323731298582,14006533511814221),(577076124156507,5439393586742556),(8610882487532388,12700900348162794),(-2719696793371279,-1359848396685640),(0,4305441243766194)]),((366,8869,2,0),[(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6824863682284246,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((366,8906,2,0),[(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6824863682284246,8610882487532388),(-1359848396685640,0),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L8465S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S19O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L8465S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S21O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L8465S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S23O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L8465S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S25O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L8465S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S26O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L8471S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8471S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8471S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L8603S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8603S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8603S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L8603S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8603S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8603S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L8772S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8772S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8772S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L8772S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8772S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8772S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L8772S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8772S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8772S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L8772S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8772S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8772S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L8772S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8772S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8772S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L8772S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8772S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8772S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L8869S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8869S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8869S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP366L8906S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8906S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8906S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0007
