import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0019
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1870,15,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16085026164926968,-13598483966856393),(12943105377274659,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,7578043522237868)]),((783,1870,16,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,7574051531528167)]),((783,1870,17,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16084991577281830,-13598483966856393),(12943134920888214,15069044353181679),(-2719696793371279,0),(4305441243766194,6267629337222024)]),((783,1870,18,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6179001378859134)]),((783,1870,19,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,7580855930133168)]),((783,1870,20,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17078436655915816),(-5439393586742557,-2719696793371279),(4305441243766194,8313349475990381)]),((783,1870,21,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6269520849065519)]),((783,1870,22,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17078399906542856),(-2719696793371279,0),(4305441243766194,6867423059050869)]),((783,1873,0,0),[(2358079250676146,4716158501352293),(435065621749749076,436834181187756186),(0,7074237752028440),(-19037877553598949,-18357953355256130),(12916323731298582,13339432953122369),(-16318180760227671,-13598483966856393),(13497212422755636,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1873,1,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17143333166258254),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1873,2,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13783335834857680),(-13598483966856393,-11922488100504911),(15069044353181679,16003400763552684),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1873,3,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13783326467370455),(-13598483966856393,-11922516202966586),(15069044353181679,16003387793185757),(-2719696793371279,0),(0,4305441243766194)]),((783,1873,4,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(179574009525979,4305441243766194)]),((783,1873,5,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17143329563378552),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1873,6,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(12916323731298582,13783331511402038),(-13598483966856393,-11922502512023718),(15069044353181679,16003394278369221),(-5439393586742557,-2719696793371279),(656661575043577,4305441243766194)]),((783,1873,7,0),[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8174682562599732)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1870S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1870S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S16O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1870S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S17O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1870S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S18O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1870S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S19O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1870S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S20O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1870S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S21O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1870S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S22O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1873S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1873S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1873S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1873S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1873S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1873S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L1873S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L1873S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1873S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1873S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0019
