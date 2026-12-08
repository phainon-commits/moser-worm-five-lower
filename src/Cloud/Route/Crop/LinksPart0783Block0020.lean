import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0020
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0020
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1873,8,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17143333166258254),(-5439393586742557,-2719696793371279),(4305441243766194,8015458338206004)]),((783,1873,9,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6551667402552609)]),((783,1873,10,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17143325239922910),(-2719696793371279,0),(4305441243766194,6392451825070165)]),((783,1873,11,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13783335834857680),(-13598483966856393,-11922488100504911),(15069044353181679,16003400763552684),(-5439393586742557,-2719696793371279),(4305441243766194,7189857013364564)]),((783,1873,12,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13783326467370455),(-13598483966856393,-11922516202966586),(15069044353181679,16003387793185757),(-2719696793371279,0),(4305441243766194,6266175935550279)]),((783,1873,13,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(12916323731298582,13130275698364118),(-15053648527639536,-13598483966856393),(15069044353181679,15587265275679889),(-5439393586742557,-3981536593958185),(4305441243766194,5176149901899437)]),((783,1873,14,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-18048760614350851,-17678029156913310),(12916323731298582,13130275698364118),(-13598483966856393,-12822085368663899),(15069044353181679,15404234663367909),(-5439393586742557,-4523868707997424),(4305441243766194,4870200563373799)]),((783,1945,11,0),[(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,13835989039397134),(-13598483966856393,-10878787173485114),(12916323731298582,15772962018971271),(-5439393586742557,0),(4305441243766194,7663533372380406)]),((783,1980,0,0),[(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19717801751941769,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(1535783677856688,4305441243766194)]),((783,1980,1,0),[(0,4716158501352293),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12310180294283116),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1980,2,0),[(0,4716158501352293),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12310180294283116),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1873S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1873S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1873S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1873S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1873S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1873S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1873S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1945S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1945S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1945S0O0.localLedger at h
  simp at h
theorem linksP783L1945S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1945S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1945S1O0.localLedger at h
  simp at h
theorem linksP783L1945S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1945S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1945S2O0.localLedger at h
  simp at h
theorem linksP783L1945S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1945S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1945S3O0.localLedger at h
  simp at h
theorem linksP783L1945S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1945S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1945S4O0.localLedger at h
  simp at h
theorem linksP783L1945S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1945S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1945S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1980S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1980S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1980S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1980S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1980S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1980S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1980S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1980S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1980S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0020
