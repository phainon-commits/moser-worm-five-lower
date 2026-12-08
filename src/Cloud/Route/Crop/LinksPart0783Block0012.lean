import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0012
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1695,12,0),[(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(450180539327895,2152720621883097)]),((783,1695,19,0),[(0,2358079250676146),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,14810323002940381),(-5439393586742557,-2719696793371279),(705055455199450,2152720621883097)]),((783,1695,20,0),[(0,2358079250676146),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,14859283255785391),(-5439393586742557,-2719696793371279),(705056896351330,2152720621883097)]),((783,1703,1,0),[(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,14887467863117386),(-5439393586742557,-4079545190056918),(2522945334290567,3229080932824645)]),((783,1704,1,0),[(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2345069722256061,3229080932824645)]),((783,1720,0,0),[(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(13275871669997452,14742176695106831),(-5439393586742557,-2719696793371279),(1184575685091768,2152720621883097)]),((783,1720,2,0),[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(0,3537118876014220),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2297059188500470,4305441243766194)]),((783,1720,5,0),[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]),((783,1720,6,0),[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(451324813921217,2152720621883097)]),((783,1720,7,0),[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(451326255073098,2152720621883097)]),((783,1720,10,0),[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,0),(483729113960073,2152720621883097)]),((783,1720,11,0),[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(483731275687894,2152720621883097)]),((783,1720,18,0),[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,14810323002940381),(-5439393586742557,-2719696793371279),(705055455199450,2152720621883097)]),((783,1720,19,0),[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,14859283255785391),(-5439393586742557,-2719696793371279),(705056896351330,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1695S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1695S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1695S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1695S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1695S19O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1695S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1695S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1695S20O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1695S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1703S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1703S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1703S0O0.localLedger at h
  simp at h
theorem linksP783L1703S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1703S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1703S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1704S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1704S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1704S0O0.localLedger at h
  simp at h
theorem linksP783L1704S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1704S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1704S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1720S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1720S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1720S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1720S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1720S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1720S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1720S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1720S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1720S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1720S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1720S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1720S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1720S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1720S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1720S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1720S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1720S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1720S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1720S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1720S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1720S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1720S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1720S18O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1720S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1720S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1720S19O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1720S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0012
