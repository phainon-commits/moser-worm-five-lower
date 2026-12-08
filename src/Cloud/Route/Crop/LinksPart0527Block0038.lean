import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0038
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0038
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2670,6,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16814808183520532),(12916323731298582,13992684042240130),(-15849904397309030,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(434018741561128,4305441243766194)]),((527,2670,7,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,13383463025383305),(-13598483966856393,-10878787173485114),(15069044353181679,17030235890111965),(-5439393586742557,-2719696793371279),(1025669955263687,4305441243766194)]),((527,2670,10,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13381836685485868),(-16318180760227671,-13598483966856393),(15069044353181679,17089752580483532),(-5439393586742557,-2719696793371279),(4305441243766194,8026709410939086)]),((527,2670,11,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16814808183520532),(12916323731298582,13992684042240130),(-15849904397309030,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,7128519427591658)]),((527,2670,12,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13381836685485868),(-16318180760227671,-13598483966856393),(15069044353181679,17052185353831858),(-2719696793371279,0),(4305441243766194,6475005328255657)]),((527,2670,13,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16814808183520532),(12916323731298582,13992684042240130),(-15849904397309030,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-307378240615410),(4305441243766194,5744982637298006)]),((527,2670,14,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13383463025383305),(-13598483966856393,-10878787173485114),(15069044353181679,17030235890111965),(-5439393586742557,-2719696793371279),(4305441243766194,8537857880582472)]),((527,2670,16,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13383463025383305),(-13598483966856393,-10878787173485114),(15069044353181679,17030235890111965),(-2719696793371279,0),(4305441243766194,6988406318288669)]),((527,2670,17,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,7425147395752550)]),((527,2713,0,0),[(0,2358079250676146),(313919300246262037,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6996342021120065,7534522176590839),(-13598483966856393,-10878787173485114),(10923588982578194,12916323731298582),(-2719696793371279,0),(112824898440826,4305441243766194)]),((527,2713,1,0),[(0,2358079250676146),(313919300246262037,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6996342021120065,7534522176590839),(-13598483966856393,-10878787173485114),(10923563041844341,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((527,2713,2,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(9922004998697625,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]),((527,2713,3,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(9922000675241983,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,2713,4,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(12916323731298582,15076440344633733),(-5439393586742557,0),(830768574909899,4305441243766194)]),((527,2713,5,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(12916323731298582,15444094762661870),(-5439393586742557,0),(368166026945806,4305441243766194)]),((527,2713,6,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(12916323731298582,15076435300602150),(-5439393586742557,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2670S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2670S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2670S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2670S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2670S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2670S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2670S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2670S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2670S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2713S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2713S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2713S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2713S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2713S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2713S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2713S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2713S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2713S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2713S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2713S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2713S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2713S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2713S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2713S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2713S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2713S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2713S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2713S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2713S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2713S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0038
