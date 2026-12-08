import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part1008Block0002
import Cloud.Route.Crop.Target1008
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart1008Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((1008,3052,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(13772256259198407,14958332363542030),(-11186945797843955,-10763603109415486),(13598483966856391,15661439201254711),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-8094618649288250,-4305441243766195)]),((1008,3053,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(15120575620981963,16318180760227669),(-11191061007039461,-10763603109415486),(13598483966856391,16094733043419817),(-12902746639429957,-10763603109415486),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292)]),((1008,3391,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(221069929750888758,222838489188895868),(21757574346970226,24477271140341504),(-11301783264886261,-10763603109415486),(16318180760227669,19037877553598947),(-12916323731298583,-8718068158663806),(0,5439393586742556),(-8610882487532389,-6458161865649292)]),((1008,3391,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(21757574346970226,24477271140341504),(-11797176341593253,-10763603109415486),(16318180760227669,21757574346970226),(-12916323731298583,-9226855300950569),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target1008.rows batchQueries = true := by native_decide
theorem linksP1008L3052S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3052S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3052S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP1008L3053S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3053S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3053S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP1008L3391S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3391S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3391S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP1008L3391S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3391S1O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3391S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart1008Block0002
