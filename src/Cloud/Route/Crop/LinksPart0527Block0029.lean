import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0029
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0029
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2483,0,0),[(0,2358079250676146),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(9687242798473936,10613347893751658),(-16318180760227671,-14958332363542032),(14158801296079527,15069044353181679),(-4079545190056918,-2719696793371279),(3127265714176874,4305441243766194)]),((527,2483,1,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(14076683020762024,15069044353181679),(-5439393586742557,-4079545190056918),(907878126865826,2152720621883097)]),((527,2483,3,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(13033874887332356,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3867113458081598)]),((527,2483,4,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(13237821657465724,15069044353181679),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((527,2484,0,0),[(0,2358079250676146),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-18357953355256130,-18017991256084720),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(13912539424423326,15069044353181679),(-5439393586742557,-4079545190056918),(672358601328799,2152720621883097)]),((527,2484,1,0),[(0,2358079250676146),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-18357953355256130,-18017991256084720),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14550855856600789),(-5439393586742557,-4079545190056918),(441415453589121,2152720621883097)]),((527,2484,10,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10595378170950480),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(549903205444804,2152720621883097)]),((527,2487,5,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(4305441243766194,6014211425901916)]),((527,2488,0,0),[(0,2358079250676146),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15861618079795836),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((527,2488,1,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(2667332900071886,4305441243766194)]),((527,2489,0,0),[(0,2358079250676146),(313035020527258482,313919300246262037),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-12918559768513574),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(3485781788129121,4305441243766194)]),((527,2490,0,0),[(0,1179039625338073),(313035020527258482,313477160386760259),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(16145404664123228,16414494741858615),(-4079545190056918,-2719696793371279),(2152720621883097,3602183625537991)]),((527,2491,0,0),[(0,2358079250676146),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,11301783264886259),(-15833427707856318,-13598483966856393),(13261158950446788,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2491,1,0),[(0,2358079250676146),(313035020527258482,313919300246262037),(0,3537118876014220),(-18357953355256130,-17678029156913310),(10763603109415485,11301783264886259),(-14562253926825708,-13598483966856393),(14543340249542632,15069044353181679),(-4565745699348507,-2719696793371279),(3608413004542569,4305441243766194)]),((527,2491,3,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12991609505549409,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2491,6,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12877486129264021),(-13598483966856393,-10878787173485114),(13180408328264124,15069044353181679),(-2719696793371279,0),(47033432780436,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2483S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2483S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2483S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2483S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2483S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2483S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2483S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2483S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2483S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2483S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2483S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2483S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2484S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2484S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2484S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2484S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2484S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2484S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2484S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2484S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2484S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2487S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2487S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2487S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2488S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2488S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2488S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2488S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2488S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2488S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2489S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2489S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2489S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2490S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2490S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2490S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2491S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2491S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2491S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2491S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0029
