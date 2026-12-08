import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0073
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0073
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,27131,5,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(954461920259466,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646518393220893),(-2719696793371279,0),(0,4305441243766194)]),((270,27131,7,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(1979371667906053,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298311441284036),(-2719696793371279,0),(0,4305441243766194)]),((270,27131,9,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(556762367821275,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298310720708096),(-2719696793371279,0),(0,4305441243766194)]),((270,27131,10,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(1820805329345891,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((270,27131,11,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((270,27131,13,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15947876784466759),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((270,27131,15,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,14397879746186089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((270,27131,23,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(963782570048272,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((270,27131,24,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(1788331854016758,8610882487532388),(-5439393586742557,0),(8610882487532388,16995210134802009),(-2719696793371279,0),(0,4305441243766194)]),((270,27131,25,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(132375564855196,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((270,27131,26,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(142297895554219,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L27131S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S4O0.localLedger at h
  simp at h
theorem linksP270L27131S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L27131S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S6O0.localLedger at h
  simp at h
theorem linksP270L27131S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L27131S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S8O0.localLedger at h
  simp at h
theorem linksP270L27131S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L27131S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L27131S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L27131S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S12O0.localLedger at h
  simp at h
theorem linksP270L27131S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L27131S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S14O0.localLedger at h
  simp at h
theorem linksP270L27131S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L27131S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S23O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L27131S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S24O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L27131S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S25O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L27131S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27131S26O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27131S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0073
