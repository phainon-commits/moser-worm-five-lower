import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0318Block0000
import Cloud.Route.Crop.Target0318
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0318Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((318,67,2,0),[(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,6944767518763359),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194)]),((318,67,3,0),[(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,6105254034241017),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]),((318,210,0,0),[(0,1179039625338073),(118493482346476374,120262041784483484),(0,3537118876014220),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(354258911296486,2152720621883097)]),((318,380,3,0),[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10701679695403052),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]),((318,404,5,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10662963150126474),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,6458161865649291)]),((318,718,2,0),[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10637835946509508),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]),((318,732,0,0),[(0,2358079250676146),(121588461362988816,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(2719696793371278,4079545190056917),(11839963420357033,12891531595493894),(0,1359848396685639),(2152720621883097,4305441243766194)]),((318,732,1,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11564771145270545),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(0,2073082568952380),(2152720621883097,4305441243766194)]),((318,834,0,0),[(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(0,2719696793371278),(338050996669535,4305441243766194)]),((318,834,5,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,12542486771701992),(0,1359848396685639),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]),((318,834,6,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,12389327634998436),(0,1359848396685639),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]),((318,839,0,0),[(4716158501352293,5895198126690366),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(10763603109415485,12882435765398486),(1359848396685639,2039772595028458),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((318,839,1,0),[(4716158501352293,5895198126690366),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(10763603109415485,12916323731298582),(0,2719696793371278),(683972844335833,4305441243766194)]),((318,839,3,0),[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,12637113524768539),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0318.rows batchQueries = true := by native_decide
theorem linksP318L67S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L67S2O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L67S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP318L67S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L67S3O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L67S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP318L67S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L67S4O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L67S4O0.localLedger at h
  simp at h
theorem linksP318L210S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L210S0O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L210S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP318L380S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L380S3O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L380S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP318L404S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L404S5O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L404S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP318L718S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L718S2O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L718S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP318L726S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L726S3O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L726S3O0.localLedger at h
  simp at h
theorem linksP318L732S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L732S0O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L732S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP318L732S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L732S1O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L732S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP318L834S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L834S0O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L834S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP318L834S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L834S5O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L834S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP318L834S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L834S6O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L834S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP318L839S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L839S0O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L839S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP318L839S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L839S1O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L839S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP318L839S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L839S3O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L839S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0318Block0000
