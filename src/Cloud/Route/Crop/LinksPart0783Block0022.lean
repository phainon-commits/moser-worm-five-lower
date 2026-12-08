import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0022
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,2034,12,0),[(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(4305441243766194,7513589445522822)]),((783,2034,13,0),[(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21716069893380321,-19037877553598949),(10763603109415485,12426956110605042),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(4305441243766194,6103329375904264)]),((783,2034,14,0),[(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(4305441243766194,7286431483197956)]),((783,2034,15,0),[(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-17246666638412403),(10763603109415485,11695908760660170),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,-1147855855745980),(4305441243766194,5195145004263775)]),((783,2038,0,0),[(3537118876014219,4716158501352293),(438602740625763297,440371300063770407),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(9056609867548739,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,2038,2,0),[(2358079250676146,4716158501352293),(438602740625763297,440371300063770407),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8770024566268913,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,2038,4,0),[(2358079250676146,4716158501352293),(438602740625763297,440371300063770407),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(9379033733799269,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(2152720621883097,4161814606177916)]),((783,2038,5,0),[(2358079250676146,4716158501352293),(438602740625763297,440371300063770407),(0,3537118876014220),(-21757574346970227,-19037877553598949),(8770024566268913,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((783,2038,6,0),[(2358079250676146,4716158501352293),(438602740625763297,440371300063770407),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8955600973378252,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((783,2040,0,0),[(2358079250676146,4716158501352293),(438602740625763297,439487020344766852),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(10763603109415485,11301783264886259),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4214056361855414)]),((783,2040,1,0),[(2358079250676146,4716158501352293),(438602740625763297,440371300063770407),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12276442928754558),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3525936602982698)]),((783,2043,0,0),[(2358079250676146,4716158501352293),(440371300063770407,441255579782773962),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9438938814602700,10763603109415485),(-18017991256084720,-17678029156913310),(13992684042240130,14530864197710904),(-5439393586742557,-2719696793371279),(2484559533370622,4305441243766194)]),((783,2043,1,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16502025623352277),(10763603109415485,12093059234231793),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,2043,2,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9055374800386929,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1161631105998211,4305441243766194)]),((783,2043,3,0),[(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1419935963345971,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L2034S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2034S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2034S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L2034S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2034S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2034S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L2034S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2034S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2034S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L2034S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2034S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2034S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L2038S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2038S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2038S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L2038S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2038S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2038S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L2038S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2038S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2038S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L2038S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2038S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2038S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L2038S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2038S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2038S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L2038S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2038S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2038S9O0.localLedger at h
  simp at h
theorem linksP783L2040S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2040S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2040S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L2040S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2040S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2040S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L2043S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L2043S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L2043S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L2043S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2043S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2043S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0022
