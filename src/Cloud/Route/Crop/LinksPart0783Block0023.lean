import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0023
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,2043,4,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9122492846353557,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1227598392188053,4305441243766194)]),((783,2043,5,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-16502030667383860),(10763603109415485,12093057072503972),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(506925894632763,4230781650007557)]),((783,2043,6,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9055374800386929,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(1169516368513781,4305441243766194)]),((783,2043,7,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9122499331537020,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(1235822325395602,4001354594046437)]),((783,2043,8,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9055374800386929,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,2043,9,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8195576382566970)]),((783,2043,10,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9122485640594153,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8291077914825138)]),((783,2043,11,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16502025623352277),(10763603109415485,12093059234231793),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,7067227958678937)]),((783,2043,12,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9181387679688577,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(4305441243766194,7194277746758791)]),((783,2043,13,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(4305441243766194,6746212097815909)]),((783,2043,14,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9312549074084234,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(4305441243766194,6669413834666225)]),((783,2043,15,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16502034990839502),(10763603109415485,12081124334931291),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,-495138713400039),(4305441243766194,5548042747608885)]),((783,2053,1,0),[(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12651369399173003),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,2053,3,0),[(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12651363634565480),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-5439393586742557,-2719696793371279),(203760861540750,4305441243766194)]),((783,2053,5,0),[(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-2719696793371279,0),(0,3906822236428079)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L2043S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L2043S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L2043S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L2043S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L2043S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L2043S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L2043S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L2043S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L2043S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L2043S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L2043S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L2043S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L2053S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L2053S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L2053S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S4O0.localLedger at h
  simp at h
theorem linksP783L2053S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0023
