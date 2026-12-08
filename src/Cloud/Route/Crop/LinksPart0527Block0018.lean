import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0018
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2200,3,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(12916323731298582,14692654393028325),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((527,2200,4,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(12916323731298582,14692654393028325),(-2719696793371279,0),(0,4244301816376894)]),((527,2210,0,0),[(0,1179039625338073),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8341792409797000,8610882487532388),(-16318180760227671,-14958332363542032),(12933526761299197,15021153435032192),(-5439393586742557,-2719696793371279),(44834235010398,2152720621883097)]),((527,2213,0,0),[(0,1179039625338073),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8341792409797000,8610882487532388),(-13598483966856393,-12238635570170754),(12916323731298582,14780185634809958),(-5439393586742557,-2719696793371279),(666975178478226,2152720621883097)]),((527,2213,2,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,14976417918925626),(-2719696793371279,0),(80147500120566,2152720621883097)]),((527,2219,1,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14860467882631375),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2219,5,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14770876514236198),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2219,10,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14840023702050934),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2219,11,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14792058564579587),(-2719696793371279,0),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2200S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2200S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2200S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2200S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2200S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2200S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2200S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2200S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2200S5O0.localLedger at h
  simp at h
theorem linksP527L2200S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2200S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2200S6O0.localLedger at h
  simp at h
theorem linksP527L2210S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2210S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2210S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2213S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2213S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2213S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2213S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2213S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2213S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2219S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2219S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2219S0O0.localLedger at h
  simp at h
theorem linksP527L2219S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2219S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2219S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2219S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2219S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2219S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2219S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2219S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2219S7O0.localLedger at h
  simp at h
theorem linksP527L2219S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2219S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2219S8O0.localLedger at h
  simp at h
theorem linksP527L2219S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2219S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2219S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2219S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2219S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2219S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2219S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2219S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2219S12O0.localLedger at h
  simp at h
theorem linksP527L2219S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2219S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2219S13O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0018
