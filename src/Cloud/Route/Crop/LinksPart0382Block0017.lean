import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0017
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,9750,2,0),[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((382,9750,3,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((382,9750,4,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((382,9750,8,0),[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((382,9750,9,0),[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((382,9750,10,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((382,9750,11,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((382,9750,12,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((382,9750,13,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((382,9750,14,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,14467208519137800),(12916323731298582,14219938561741008),(1849312754699176,5439393586742556),(12916323731298582,15247770965401774),(0,2719696793371278),(1288699629052514,4305441243766194)]),((382,9750,15,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,14467208519137800),(12916323731298582,14219938561741008),(1849312754699176,5439393586742556),(12916323731298582,15247770965401774),(0,2719696793371278),(0,4305441243766194)]),((382,9750,16,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(670775495987786,4305441243766194)]),((382,9750,17,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L9750S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L9750S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L9750S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L9750S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S5O0.localLedger at h
  simp at h
theorem linksP382L9750S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S6O0.localLedger at h
  simp at h
theorem linksP382L9750S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S7O0.localLedger at h
  simp at h
theorem linksP382L9750S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L9750S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L9750S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L9750S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S11O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L9750S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S12O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L9750S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S13O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L9750S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S14O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L9750S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S15O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L9750S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S16O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L9750S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L9750S17O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L9750S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0017
