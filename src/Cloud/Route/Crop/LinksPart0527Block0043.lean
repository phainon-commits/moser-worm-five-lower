import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0043
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0043
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2938,0,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(12916323731298582,13185413809033969),(-10878787173485114,-10538825074313705),(15069044353181679,16312256184845872),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2938,1,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(15069044353181679,16528603346337228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2938,2,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(12916323731298582,13510390315553293),(-10878787173485114,-10198862975142295),(15069044353181679,16505184628274901),(-2719696793371279,-904961956035112),(2152720621883097,3351037690157899)]),((527,2996,0,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(11348218619636181,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,3001,4,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-13598483966856393,-11273357985190177),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(11751465165663412,12916323731298582),(-5439393586742557,-2719696793371279),(376580912777555,2152720621883097)]),((527,3001,8,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-13598483966856393,-11603976241034700),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(12093437536600491,12916323731298582),(-5439393586742557,-2719696793371279),(329589993977601,2152720621883097)]),((527,3002,5,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(11143481377696216,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,3021,0,0),[(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(0,7074237752028440),(-16318180760227671,-13598483966856393),(11301783264886259,11570873342621646),(-10878787173485114,-10198862975142295),(13007604129698008,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,3023,2,0),[(0,4716158501352293),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(15069044353181679,16959684299789430),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,3023,3,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(15069044353181679,16592991130065758),(-5439393586742557,-2719696793371279),(2369129752905325,4305441243766194)]),((527,3023,5,0),[(0,4716158501352293),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(15069044353181679,16959662682511218),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,3023,8,0),[(0,4716158501352293),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(15069044353181679,16959680696909728),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,3023,9,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(15069044353181679,16592988247761997),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,3023,11,0),[(0,4716158501352293),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(15069044353181679,16885778428464429),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,3023,12,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(15069044353181679,16542020470347090),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,3422,0,0),[(9432317002704587,11790396253380733),(282969510081137611,297117985585194491),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,1919600614227534),(-21757574346970227,-10878787173485114),(1362181801724572,3814876025859743),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2938S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2938S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2938S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2938S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2938S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2938S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2938S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2938S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2938S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2996S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2996S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2996S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L3001S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3001S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3001S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L3001S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3001S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3001S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L3002S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3002S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3002S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L3021S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3021S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3021S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L3023S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3023S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3023S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L3023S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3023S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3023S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L3023S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3023S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3023S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L3023S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3023S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3023S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L3023S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3023S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3023S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L3023S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3023S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3023S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L3023S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3023S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3023S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L3422S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0043
