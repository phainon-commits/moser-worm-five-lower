import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0006
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1494,6,0),[(0,4716158501352293),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14735661968029862),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,1494,8,0),[(0,4716158501352293),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14340236553259508),(-2719696793371279,0),(4305441243766194,7269974249295634)]),((783,1498,1,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(11176172466959343,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1503,0,0),[(2358079250676146,3537118876014219),(435949901468752631,436834181187756186),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8341792409797000,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14674291235763700),(-5439393586742557,-2719696793371279),(169436947196724,2152720621883097)]),((783,1503,1,0),[(2358079250676146,4716158501352293),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14771615825151027),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1503,2,0),[(2358079250676146,4716158501352293),(435065621749749076,436834181187756186),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-21487144358273705,-19037877553598949),(12916323731298582,13790355685668855),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((783,1503,3,0),[(2358079250676146,4716158501352293),(435065621749749076,436834181187756186),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14771617986878848),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((783,1507,0,0),[(0,2358079250676146),(435949901468752631,436834181187756186),(0,7074237752028440),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9497504344732966,10763603109415485),(-5439393586742557,-2719696793371279),(190550542825777,2152720621883097)]),((783,1507,2,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9177833078574686,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1507,4,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9110147939342979,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1507,6,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9110147939342979,10763603109415485),(-2719696793371279,0),(0,3096759411164978)]),((783,1507,8,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9177833078574686,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1494S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1494S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1494S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1494S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1494S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1494S7O0.localLedger at h
  simp at h
theorem linksP783L1494S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1494S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1494S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1494S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1494S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1494S9O0.localLedger at h
  simp at h
theorem linksP783L1498S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1498S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1498S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1503S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1503S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1503S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1503S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1503S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1503S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1503S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1503S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1503S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1503S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1503S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1503S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1503S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1503S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1503S4O0.localLedger at h
  simp at h
theorem linksP783L1503S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1503S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1503S5O0.localLedger at h
  simp at h
theorem linksP783L1507S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1507S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1507S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1507S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1507S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0006
