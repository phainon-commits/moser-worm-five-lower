import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0037
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0037
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2658,0,0),[(4716158501352293,7074237752028440),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2778292227403070,4305441243766194)]),((527,2658,1,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9841138363788560,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,15773596125798805),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2658,2,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9841168627978056,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,15773581714279997),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2662,0,0),[(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(61754799242384,2152720621883097)]),((527,2662,1,0),[(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-12238635570170754),(13060620504511413,15069044353181679),(-5439393586742557,-2719696793371279),(517132852828235,2152720621883097)]),((527,2662,9,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12628358527092931),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2662,10,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2666,5,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12008137918506214),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2668,0,0),[(0,9432317002704587),(316572139403272702,317456419122276257),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(15069044353181679,16391528185198877),(-5439393586742557,-2719696793371279),(2073292256551029,4305441243766194)]),((527,2668,10,0),[(0,9432317002704587),(316572139403272702,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8279477362760972)]),((527,2668,11,0),[(0,9432317002704587),(316572139403272702,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12409122576656595),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,7610731008621293)]),((527,2668,12,0),[(0,9432317002704587),(316572139403272702,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16346477056830424),(-5439393586742557,-2719696793371279),(4305441243766194,6864537152409650)]),((527,2670,0,0),[(2358079250676146,4716158501352293),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-17043075832793582),(12916323731298582,13454503886769356),(-15559679466954349,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2670,1,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13383463025383305),(-13598483966856393,-10878787173485114),(15069044353181679,17030235890111965),(-5439393586742557,-2719696793371279),(461502228503134,4305441243766194)]),((527,2670,3,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13383463025383305),(-13598483966856393,-10878787173485114),(15069044353181679,17030235890111965),(-2719696793371279,0),(400741824058472,4305441243766194)]),((527,2670,5,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,13381836685485868),(-16318180760227671,-13598483966856393),(15069044353181679,17089752580483532),(-5439393586742557,-2719696793371279),(1245979563851188,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2658S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2658S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2658S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2658S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2658S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2658S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2658S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2658S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2658S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2662S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2662S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2662S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2662S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2662S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2662S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2662S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2662S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2662S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2662S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2662S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2662S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2666S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2666S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2666S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2668S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2668S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2668S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2668S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2668S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2668S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2668S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2668S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2668S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2668S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2668S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2668S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2670S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2670S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2670S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2670S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2670S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2670S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0037
