import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0009
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1529,4,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15564196036948646),(-2719696793371279,0),(0,4150824381935251)]),((783,1529,5,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,14454004685606290),(-5439393586742557,-2719696793371279),(4305441243766194,7139143599256610)]),((783,1529,6,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15564196036948646),(-5439393586742557,-2719696793371279),(4305441243766194,8388888172396281)]),((783,1529,7,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-21696025632446790,-19037877553598949),(12916323731298582,13978317919716790),(-2719696793371279,0),(4305441243766194,5755904406826334)]),((783,1529,8,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14159248053162564),(-2719696793371279,0),(4305441243766194,7010821274066047)]),((783,1533,2,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9263128373213321,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,1533,3,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9263127652637381,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1533,5,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9195569334771181,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,1533,6,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9195569334771181,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1533,9,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9263127652637381,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,1533,10,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9263127652637381,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1555,0,0),[(0,1179039625338073),(434181342030745521,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-14284290316672519),(8341792409797000,8610882487532388),(-15620746116173672,-13598483966856393),(12916323731298582,13899926463162928),(-5439393586742557,-2719696793371279),(1242151864455893,2152720621883097)]),((783,1555,5,0),[(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,13994089165323871),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((783,1601,0,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(8983494468030334,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,13454503886769356),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1529S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1529S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1529S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1529S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1529S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1529S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1529S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1529S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1529S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1529S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1529S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1529S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1529S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1529S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1529S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1533S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1533S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1533S0O0.localLedger at h
  simp at h
theorem linksP783L1533S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1533S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1533S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1533S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1533S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1533S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1533S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1533S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1533S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1533S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1533S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1533S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1533S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1533S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1533S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1533S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1533S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1533S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1533S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1533S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1533S15O0.localLedger at h
  simp at h
theorem linksP783L1555S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1555S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1555S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1555S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1555S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1555S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1601S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1601S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1601S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0009
