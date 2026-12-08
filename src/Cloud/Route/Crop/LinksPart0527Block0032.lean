import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0032
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0032
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2525,3,0),[(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(10714243657499,2152720621883097)]),((527,2525,10,0),[(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(41201091119006,2152720621883097)]),((527,2525,14,0),[(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(60988106441821,2152720621883097)]),((527,2527,3,0),[(7074237752028440,9432317002704587),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(34189887219116,2152720621883097)]),((527,2554,0,0),[(2358079250676146,4716158501352293),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,11301783264886259),(-15924736208717419,-13598483966856393),(13190731299185998,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2554,1,0),[(2358079250676146,4716158501352293),(313035020527258482,313919300246262037),(0,3537118876014220),(-17678029156913310,-16998104958570491),(10763603109415485,11301783264886259),(-14656295572228667,-13598483966856393),(14492822832090462,15069044353181679),(-4687587885107240,-2719696793371279),(3543318335816526,4305441243766194)]),((527,2554,3,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12947609697477970,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2554,6,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(13139086180387134,15069044353181679),(-2719696793371279,0),(5712005479386,2152720621883097)]),((527,2554,9,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,11576418534770836),(-15062391996100099,-13598483966856393),(14403107524633539,15069044353181679),(-5439393586742557,-2719696793371279),(1056853599659541,2152720621883097)]),((527,2554,10,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12432908788448515),(-16226506206788857,-13598483966856393),(12947910177645108,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2554,12,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12550854099521676),(-16318180760227671,-13598483966856393),(15069044353181679,16532774760456083),(-2719696793371279,0),(2152720621883097,3766614731676900)]),((527,2554,16,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16750690615769644),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2554,17,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12432918876511680),(-16226519897731724,-13598483966856393),(12947893604398479,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2554,19,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12378472879032562),(-16007767453751383,-13598483966856393),(13118564177605132,15069044353181679),(-2719696793371279,0),(4305441243766194,5927580183469817)]),((527,2554,20,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17085313112114855),(-2719696793371279,0),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2525S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2525S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2525S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2525S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2525S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2525S8O0.localLedger at h
  simp at h
theorem linksP527L2525S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2525S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2525S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2525S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2525S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2525S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2527S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2527S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2527S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2554S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2554S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2554S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2554S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2554S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2554S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2554S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2554S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2554S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2554S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S19O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2554S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S20O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0032
