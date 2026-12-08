import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0036
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0036
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2635,3,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8957148049922247,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14143156151262013),(-2719696793371279,0),(671252517260317,2152720621883097)]),((527,2648,2,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10763603109415485,12656917833913923),(-14958332363542032,-13598483966856393),(13172261496682196,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2648,4,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10763603109415485,11877449221927445),(-16318180760227671,-14958332363542032),(15069044353181679,16148079442013917),(-5439393586742557,-2719696793371279),(3269888589480204,4305441243766194)]),((527,2648,5,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10763603109415485,12633733303032220),(-14958332363542032,-13598483966856393),(15069044353181679,15912898587168868),(-5439393586742557,-2719696793371279),(3274180339781103,4305441243766194)]),((527,2648,7,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12619688557378287),(-14958332363542032,-13598483966856393),(13493406340638553,15069044353181679),(-5439393586742557,-2719696793371279),(439979345739945,2152720621883097)]),((527,2648,8,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12457956728712039),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2653,0,0),[(0,2358079250676146),(314803579965265592,315687859684269147),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10828081685712504,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2653,8,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10572822702864728),(-13598483966856393,-10878787173485114),(11384387928963519,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2653,10,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10299873580680639),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2656,7,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(153554012318884,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2635S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2635S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2635S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2648S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2648S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2648S0O0.localLedger at h
  simp at h
theorem linksP527L2648S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2648S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2648S1O0.localLedger at h
  simp at h
theorem linksP527L2648S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2648S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2648S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2648S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2648S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2648S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2648S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2648S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2648S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2648S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2648S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2648S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2648S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2648S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2648S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2653S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2653S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2653S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2653S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2653S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2653S3O0.localLedger at h
  simp at h
theorem linksP527L2653S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2653S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2653S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2653S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2653S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2653S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2656S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2656S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2656S0O0.localLedger at h
  simp at h
theorem linksP527L2656S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2656S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2656S1O0.localLedger at h
  simp at h
theorem linksP527L2656S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2656S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2656S3O0.localLedger at h
  simp at h
theorem linksP527L2656S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2656S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2656S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0036
