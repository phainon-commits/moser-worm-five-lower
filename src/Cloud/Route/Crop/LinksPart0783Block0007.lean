import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0007
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1507,10,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9177833078574686,10763603109415485),(-2719696793371279,0),(0,3009244742629974)]),((783,1507,12,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,7349177794934303)]),((783,1507,13,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14424484851056772),(-5439393586742557,-2719696793371279),(689162432258444,4305441243766194)]),((783,1507,14,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,14467325252440142),(-5439393586742557,-2719696793371279),(1364892608412279,4305441243766194)]),((783,1507,15,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,14467325252440142),(-2719696793371279,0),(1430809454286294,4305441243766194)]),((783,1507,16,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14424484851056772),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1507,17,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14424484851056772),(-2719696793371279,0),(0,4305441243766194)]),((783,1507,18,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,14467325252440142),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1507,19,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,14467325252440142),(-2719696793371279,0),(0,4263036070250814)]),((783,1507,20,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14424484851056772),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,1507,21,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14203730647114057),(-2719696793371279,0),(4305441243766194,7250341437224060)]),((783,1507,22,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,14467325252440142),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,1507,23,0),[(0,2358079250676146),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,14336790759112614),(-2719696793371279,0),(4305441243766194,7097602396293745)]),((783,1510,0,0),[(589519812669036,1179039625338073),(435065621749749076,436834181187756186),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8341792409797000,8610882487532388),(-16318180760227671,-14958332363542032),(11265282490626347,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,1510,1,0),[(0,589519812669036),(435065621749749076,436834181187756186),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8341792409797000,8610882487532388),(-16318180760227671,-14958332363542032),(11290456531679437,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1507S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1507S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1507S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1507S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1507S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1507S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S16O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1507S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S17O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1507S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S18O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1507S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S19O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1507S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S20O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1507S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S21O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1507S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S22O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1507S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1507S23O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1507S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1510S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1510S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1510S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L1510S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1510S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1510S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L1510S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1510S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1510S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0007
