import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0006
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,6955,3,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,11204015521295600),(10878787173485113,15630186381568581),(12916323731298582,16143334449446519),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]),((366,7241,2,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(9947893130507631,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]),((366,7360,0,0),[(9432317002704587,10611356628042660),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(4944908435720441,8610882487532388),(-4759469388399738,-4079545190056918),(0,2152720621883097)]),((366,7711,0,0),[(11790396253380733,12969435878718806),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10701237261775659),(0,2719696793371278),(7332886293498267,8610882487532388),(-3059658892542689,-2719696793371279),(0,2152720621883097)]),((366,7863,1,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(12916323731298582,14121087792511958),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((366,7933,0,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,5185973513694628),(8909903488391279,12916323731298582),(-5439393586742557,-2719696793371279),(495734629702732,4305441243766194)]),((366,7933,1,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(13454503886769356,13992684042240130),(0,2537669583056278),(10124174828562018,12778787401558390),(-5439393586742557,-2719696793371279),(1611678338777136,4305441243766194)]),((366,8425,4,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(5289438130669926,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]),((366,8465,8,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,16991381714830774),(-2719696793371279,0),(0,4305441243766194)]),((366,8465,12,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(73077929569504,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((366,8465,13,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(73078650145445,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((366,8465,14,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(735071766571889,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((366,8465,15,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(1524720675444045,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((366,8465,16,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,15525150909043254),(0,5439393586742556),(1524722116595926,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((366,8465,17,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,15525150909043254),(5439393586742556,10878787173485113),(668351478524350,8610882487532388),(-2719696793371279,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L6955S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6955S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6955S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L7241S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L7241S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L7241S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L7360S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L7360S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L7360S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L7711S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L7711S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L7711S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L7863S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L7863S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L7863S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L7933S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L7933S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L7933S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L7933S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L7933S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L7933S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L8425S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8425S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8425S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L8465S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S6O0.localLedger at h
  simp at h
theorem linksP366L8465S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S8O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L8465S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S12O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L8465S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S13O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L8465S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S14O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L8465S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S15O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L8465S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S16O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L8465S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L8465S17O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L8465S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0006
