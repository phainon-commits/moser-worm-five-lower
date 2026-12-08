import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0021
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0021
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1980,3,0),[(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12310180294283116),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,1980,4,0),[(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12112024072406635),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,7521779511661173)]),((783,2018,0,0),[(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2360886364147386,4305441243766194)]),((783,2018,1,0),[(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7412014899239137,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(135507187892085,4305441243766194)]),((783,2018,2,0),[(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7412014899239137,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(199668710775336,3208743397483381)]),((783,2018,3,0),[(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(7626764543870672,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,14775642403505866),(-2719696793371279,0),(4305441243766194,6056275046421556)]),((783,2018,4,0),[(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7390807628737834,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(2270333747447743,4305441243766194)]),((783,2018,5,0),[(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7390812672769417,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(17210956335959,4305441243766194)]),((783,2018,6,0),[(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7390807628737834,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(4305441243766194,7405022430313697)]),((783,2034,1,0),[(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-17246665917836463),(10763603109415485,11703139740221877),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,2034,3,0),[(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12615187119478738),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1746046296107481,4305441243766194)]),((783,2034,5,0),[(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-17246665917836463),(10763603109415485,11703139740221877),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(896334500300950,3901501503684319)]),((783,2034,9,0),[(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12615187119478738),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,7588777942021698)]),((783,2034,11,0),[(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-17246666638412403),(10763603109415485,11703139740221877),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6588950722283773)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1980S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1980S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1980S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1980S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1980S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1980S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1980S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1980S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1980S5O0.localLedger at h
  simp at h
theorem linksP783L2018S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2018S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2018S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L2018S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2018S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2018S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L2018S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2018S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2018S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L2018S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2018S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2018S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L2018S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2018S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2018S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L2018S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2018S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2018S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L2018S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2018S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2018S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L2018S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2018S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2018S7O0.localLedger at h
  simp at h
theorem linksP783L2034S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2034S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2034S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L2034S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2034S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2034S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L2034S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2034S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2034S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L2034S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2034S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2034S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L2034S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2034S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2034S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0021
