import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0019
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,12286,1,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-9149062643003164,-8879972565267777),(10878787173485113,12238635570170752),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2541706970050222)]),((880,12286,2,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12336161380389431,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2907515993095048)]),((880,12286,3,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12761735692505255,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2300399778560068)]),((880,12286,4,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12730443241142404,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2483934794030313)]),((880,12286,6,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12516771578117676,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12286,8,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12914414205056578,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12286,9,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12690119090942839,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2337938902750067)]),((880,12286,10,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12687131583094026,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2337827213479309)]),((880,12286,11,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12871140016957100,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12286,12,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12867797985745621,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12286,14,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12516768695813915,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12286,16,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12914409881600936,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12286,17,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12871139296381160,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12286,18,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12867795824017800,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,12306,0,0),[(71921417145622478,72510936958291515),(343542670832881130,343984810692382908),(0,3537118876014220),(16998104958570488,17678029156913308),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12690292749744470,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,12306,1,0),[(71921417145622478,72510936958291515),(343542670832881130,343984810692382908),(0,3537118876014220),(16318180760227669,16998104958570488),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12704579608914370,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L12286S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L12286S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L12286S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L12286S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L12286S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L12286S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L12286S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L12286S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S10O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L12286S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L12286S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S12O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L12286S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S14O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L12286S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S16O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L12286S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S17O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L12286S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S18O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L12306S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12306S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12306S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L12306S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12306S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12306S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0019
