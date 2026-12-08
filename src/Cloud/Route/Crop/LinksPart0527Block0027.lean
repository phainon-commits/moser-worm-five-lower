import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0027
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2445,4,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(16145404664123228,16798108115526303),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2445,5,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(16145404664123228,16798093704007495),(-4079545190056918,-2719696793371279),(2152720621883097,4068871839084035)]),((527,2455,2,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11104073079516873,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2455,4,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11104073079516873,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2455,6,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10929050948206269,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]),((527,2455,8,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11104072358940933,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2455,10,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11104073079516873,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2455,13,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11587882177406329,12916323731298582),(-2719696793371279,0),(4305441243766194,6110419122581655)]),((527,2455,14,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(11077986068747322,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2457,0,0),[(0,2358079250676146),(313035020527258482,313477160386760259),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(9687242798473936,10185615456694399),(-12238635570170754,-10878787173485114),(11944178877462208,12916323731298582),(-5439393586742557,-4759469388399738),(0,2152720621883097)]),((527,2457,2,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11914180580488278,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3939974494293049)]),((527,2458,0,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2641797129896725,4305441243766194)]),((527,2458,1,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(11251158481618973,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2458,2,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(11251158481618973,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3922870903772207)]),((527,2459,0,0),[(2358079250676146,3537118876014219),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10664601019238956),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2445S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2445S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2445S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2445S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2445S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2445S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2455S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2455S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2455S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2455S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2455S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2455S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2455S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2455S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2455S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2455S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2455S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2455S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2455S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2455S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2455S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2455S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2455S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2455S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2455S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2455S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2455S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2457S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2457S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2457S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2457S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2457S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2457S1O0.localLedger at h
  simp at h
theorem linksP527L2457S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2457S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2457S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2458S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2458S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2458S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2458S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2458S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2458S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2458S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2458S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2458S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2459S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2459S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2459S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0027
