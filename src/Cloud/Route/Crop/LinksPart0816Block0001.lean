import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0816Block0001
import Cloud.Route.Crop.Target0816
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0816Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((816,2260,0,0),[(72805696864626033,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-339962099171410,0),(-9687242798473938,-8902224310594657),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2257104693758320)]),((816,2368,2,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-10763603109415486,-9174426916104513),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((816,2368,3,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-10763603109415486,-9045247105544898),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((816,2408,1,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-2719696793371279,0),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8296369824531283,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((816,2426,0,0),[(70742377520284405,75458536021636699),(353711887601422013,357249006477436233),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4854889045216679),(0,5439393586742556),(-4305441243766195,0)]),((816,2426,1,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4627855742529498),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0816.rows batchQueries = true := by native_decide
theorem linksP816L2260S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2260S0O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2260S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP816L2368S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2368S2O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2368S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP816L2368S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2368S3O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2368S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP816L2408S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2408S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2408S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP816L2426S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2426S0O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2426S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP816L2426S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2426S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2426S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0816Block0001
