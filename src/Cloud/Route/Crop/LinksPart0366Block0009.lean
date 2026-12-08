import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0009
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,9452,9,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]),((366,9452,10,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,14467208519137800),(12916323731298582,14219938561741008),(1849312754699176,5439393586742556),(12916323731298582,15247770965401774),(-2719696793371279,0),(1008785419828720,4305441243766194)]),((366,9452,11,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,14467208519137800),(12916323731298582,14219938561741008),(1849312754699176,5439393586742556),(12916323731298582,15247770965401774),(-2719696793371279,0),(0,4305441243766194)]),((366,9452,12,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(-2719696793371279,0),(390862007339932,4305441243766194)]),((366,9452,13,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(-2719696793371279,0),(0,4305441243766194)]),((366,9452,14,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((366,9464,0,0),[(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11703145504829400),(5439393586742556,10878787173485113),(4025265465476042,8610882487532388),(-2719696793371279,0),(4305441243766194,5381801554707742)]),((366,9464,1,0),[(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11614984479675876),(0,5439393586742556),(3975960777331530,8610882487532388),(-2719696793371279,0),(4305441243766194,5381801554707742)]),((366,9464,2,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,10223976758032370),(0,10878787173485113),(5361042482441356,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((366,9464,3,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,14151949339462462),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((366,9464,4,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,14151949339462462),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((366,9464,7,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17203979719704336),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((366,9464,8,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12087383978125366),(10878787173485113,21757574346970226),(3729947504374759,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((366,9464,9,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,14242984742042159),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((366,9464,10,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,14151949339462462),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((366,9684,0,0),[(12969435878718806,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,5779355685913965),(3229080932824645,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,3455694860314526)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L9452S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9452S9O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9452S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L9452S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9452S10O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9452S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L9452S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9452S11O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9452S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L9452S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9452S12O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9452S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L9452S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9452S13O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9452S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L9452S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9452S14O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9452S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L9464S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9464S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9464S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L9464S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9464S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9464S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L9464S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9464S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9464S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L9464S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9464S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9464S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L9464S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9464S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9464S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L9464S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9464S7O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9464S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L9464S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9464S8O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9464S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L9464S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9464S9O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9464S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L9464S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9464S10O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9464S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP366L9684S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9684S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9684S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0009
