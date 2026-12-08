import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0001
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,505,2,0),[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(13598483966856391,16318180760227669),(-12054084722768558,-8610882487532389),(13598483966856391,16318180760227669),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]),((880,505,3,0),[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(13598483966856391,16318180760227669),(-12054112104654293,-8610882487532389),(13598483966856391,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,505,4,0),[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(13598483966856391,16318180760227669),(-10663256424534208,-8610882487532389),(16318180760227669,19037877553598947),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]),((880,505,5,0),[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(13598483966856391,16318180760227669),(-10663258586262029,-8610882487532389),(16318180760227669,19037877553598947),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,505,14,0),[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,19037877553598947),(-11710351264233192,-8610882487532389),(16318180760227669,19037877553598947),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]),((880,505,15,0),[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,19037877553598947),(-11710351264233192,-8610882487532389),(16318180760227669,19037877553598947),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,505,16,0),[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(19037877553598947,21757574346970226),(-12544981405607585,-8610882487532389),(16318180760227669,19037877553598947),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]),((880,505,17,0),[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(19037877553598947,21757574346970226),(-12608167989243503,-8610882487532389),(16318180760227669,19037877553598947),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,533,0,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(2652839157010665,3537118876014220),(1359848396685639,2719696793371278),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-12904464492471821,-10763603109415486),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]),((880,533,1,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(1768559438007110,3537118876014220),(1651875667611194,2719696793371278),(-11227532237685818,-10763603109415486),(4079545190056917,5400811068590889),(-12090775008500791,-10763603109415486),(2719696793371278,4098512009815596),(-6206146195109162,-4305441243766195)]),((880,533,2,0),[(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(1768559438007110,3537118876014220),(1421916826606074,2719696793371278),(-11305889827170482,-10763603109415486),(4079545190056917,5216136822558905),(-12341317101242845,-10763603109415486),(2719696793371278,4582218065345578),(-6458161865649292,-4305441243766195)]),((880,534,0,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(2652839157010665,3537118876014220),(1359848396685639,2719696793371278),(-11032693187150874,-10763603109415486),(4079545190056917,5439393586742556),(-12612802733692023,-10763603109415486),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]),((880,534,1,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(1768559438007110,3537118876014220),(1359848396685639,2719696793371278),(-11556898853121902,-10763603109415486),(4079545190056917,5439393586742556),(-12854337627179336,-10763603109415486),(2719696793371278,5380270330834437),(-6458161865649292,-4305441243766195)]),((880,1128,3,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-8187207613595405,-6458161865649292),(0,2719696793371278),(-8610882487532389,-5287295858399179),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,1128,4,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-8062402419569833,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-5493938303125506),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L505S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L505S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L505S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L505S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L505S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L505S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L505S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L505S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L505S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L505S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L505S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L505S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L505S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L505S14O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L505S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L505S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L505S15O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L505S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L505S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L505S16O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L505S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L505S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L505S17O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L505S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L533S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L533S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L533S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L533S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L533S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L533S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L533S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L533S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L533S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L534S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L534S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L534S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L534S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L534S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L534S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L1128S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1128S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1128S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L1128S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1128S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1128S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L1128S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1128S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1128S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0001
