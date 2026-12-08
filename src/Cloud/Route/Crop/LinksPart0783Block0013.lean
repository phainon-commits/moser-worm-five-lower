import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0013
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1722,0,0),[(4716158501352293,5895198126690366),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(585411746634814,2152720621883097)]),((783,1722,1,0),[(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,14837121942739026),(-5439393586742557,-2719696793371279),(477714466585727,2152720621883097)]),((783,1722,6,0),[(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(348170765176221,2152720621883097)]),((783,1722,7,0),[(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,14788561609540926),(-2719696793371279,0),(510119487200524,2152720621883097)]),((783,1722,14,0),[(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,14963055558687232),(-5439393586742557,-2719696793371279),(575769719976599,2152720621883097)]),((783,1722,15,0),[(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,14506746520986411),(-5439393586742557,-2719696793371279),(730224452220957,2152720621883097)]),((783,1760,0,0),[(2358079250676146,2947599063345182),(431970642733236633,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10494513031680097,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2508156233690222,3229080932824645)]),((783,1760,1,0),[(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2450782536165343,4305441243766194)]),((783,1767,0,0),[(2358079250676146,2947599063345182),(431970642733236633,432412782592738411),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10494513031680097,10763603109415485),(-15949809369138856,-14958332363542032),(15069044353181679,15575799471316574),(-5439393586742557,-4079545190056918),(2753802012917399,3229080932824645)]),((783,1767,1,0),[(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2437095196177839,4305441243766194)]),((783,1774,0,0),[(2358079250676146,3537118876014219),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(10494513031680097,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2238005828458567,4305441243766194)]),((783,1776,0,0),[(4716158501352293,5895198126690366),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,15338134430917066),(-5439393586742557,-2719696793371279),(2152720621883097,4054236941734932)]),((783,1779,0,0),[(4716158501352293,5305678314021329),(432412782592738411,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10629058070547791,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15338134430917066),(-4079545190056918,-2719696793371279),(2152720621883097,3305717786963684)]),((783,1779,1,0),[(4716158501352293,5305678314021329),(432412782592738411,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10629058070547791,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15338134430917066),(-5439393586742557,-4079545190056918),(2152720621883097,4122612392717522)]),((783,1779,2,0),[(4716158501352293,5895198126690366),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10494513031680097,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15338134430917066),(-5439393586742557,-2719696793371279),(2152720621883097,4090486234991652)]),((783,1780,0,0),[(4716158501352293,5305678314021329),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-15978218661056262,-15638256561884852),(10629058070547791,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15338134430917066),(-5439393586742557,-4079545190056918),(2152720621883097,3929668096617804)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1722S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1722S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1722S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1722S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1722S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1722S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1722S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1722S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1722S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1722S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1722S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1722S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1722S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1722S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1722S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1722S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1722S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1722S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1760S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1760S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1760S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1760S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1760S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1760S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1767S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1767S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1767S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1767S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1767S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1767S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1774S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1774S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1774S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1776S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1776S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1776S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1779S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1779S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1779S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1779S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1779S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1779S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L1779S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1779S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1779S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L1780S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1780S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1780S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0013
