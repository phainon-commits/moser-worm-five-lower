import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0008
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1510,4,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-19037877553598949,-18357953355256130),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(12916323731298582,14517857801987060),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1510,5,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-19037877553598949,-18357953355256130),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(12916323731298582,14517857801987060),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,1510,6,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-19037877553598949,-18357953355256130),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(12916323731298582,14517857801987060),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1510,7,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-19037877553598949,-18357953355256130),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(12916323731298582,14517857801987060),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((783,1510,8,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-19037877553598949,-18357953355256130),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(12916323731298582,14073668131027478),(-2719696793371279,0),(4305441243766194,6453929923151444)]),((783,1513,1,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(9604288655065593,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,1513,2,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(9604288655065593,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4049986984838575)]),((783,1527,0,0),[(0,2358079250676146),(436834181187756186,437718460906759741),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14370619637785600),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1527,1,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14862582052440447),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1527,2,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14862581331864507),(-2719696793371279,0),(0,4305441243766194)]),((783,1527,3,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14862581331864507),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,1527,4,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14444072987420043),(-2719696793371279,0),(4305441243766194,7353534397069836)]),((783,1529,0,0),[(0,2358079250676146),(436834181187756186,437718460906759741),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14860103271205543),(-5439393586742557,-2719696793371279),(1089512263005351,4305441243766194)]),((783,1529,1,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,14454004685606290),(-5439393586742557,-2719696793371279),(0,4279784416833050)]),((783,1529,2,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15564196036948646),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1529,3,0),[(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,14454004685606290),(-2719696793371279,0),(0,2897899186594747)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1510S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1510S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1510S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1510S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1510S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1510S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1510S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1510S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1510S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1510S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1510S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1510S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1510S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1510S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1510S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1513S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1513S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1513S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1513S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1513S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1513S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1527S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1527S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1527S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1527S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1527S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1527S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1527S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1527S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1527S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1527S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1527S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1527S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1527S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1527S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1527S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1529S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1529S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1529S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1529S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1529S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1529S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L1529S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1529S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1529S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L1529S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1529S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1529S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0008
