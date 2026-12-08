import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0017
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1851,1,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12240258487332472),(-16045470869255788,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1851,3,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12240253443300889),(-16045467266376086,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1851,4,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16120572896641818),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((783,1851,5,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12044029806096506),(-15393696240239863,-13598483966856393),(15069044353181679,16120572896641818),(-2719696793371279,-990481349791205),(2152720621883097,3327941069540922)]),((783,1851,7,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12240258487332472),(-16045470869255788,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((783,1851,8,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16666871060656906),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((783,1851,9,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12240224620263274),(-16045444207945994,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6143124623363590)]),((783,1857,3,0),[(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-16318180760227671,-13598483966856393),(13359173131009058,15683485222150615),(-5439393586742557,-2719696793371279),(1071303308991966,4305441243766194)]),((783,1857,4,0),[(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-13598483966856393,-11311619126472436),(13291598239896230,15584670481718583),(-5439393586742557,-2719696793371279),(1071303308991966,4305441243766194)]),((783,1857,5,0),[(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-13598483966856393,-11311619126472436),(13291597519320290,15584670481718583),(-2719696793371279,0),(990938194937406,4305441243766194)]),((783,1857,6,0),[(0,2358079250676146),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-16318180760227671,-13598483966856393),(13359173131009058,15683485222150615),(-5439393586742557,-2719696793371279),(2061114523158619,4305441243766194)]),((783,1857,7,0),[(0,2358079250676146),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-13598483966856393,-11311619126472436),(13291598239896230,15584670481718583),(-5439393586742557,-2719696793371279),(2061114523158619,4305441243766194)]),((783,1857,8,0),[(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-16318180760227671,-13598483966856393),(13359172410433118,15683485222150615),(-5439393586742557,-2719696793371279),(4305441243766194,7210188784098306)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1851S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1851S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1851S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1851S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1851S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1851S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1851S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1851S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1851S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1851S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1851S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1851S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1851S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1851S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1851S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1851S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1851S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1851S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1851S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1851S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1851S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1857S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S0O0.localLedger at h
  simp at h
theorem linksP783L1857S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S1O0.localLedger at h
  simp at h
theorem linksP783L1857S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S2O0.localLedger at h
  simp at h
theorem linksP783L1857S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1857S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1857S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1857S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1857S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1857S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0017
