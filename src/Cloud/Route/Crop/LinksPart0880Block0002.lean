import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0002
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,1129,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-8382432532546423,-6458161865649292),(0,2719696793371278),(-8610882487532389,-5018483562688808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,1129,3,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-8382432532546423,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4815480747037336),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,1129,4,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-6726855266329500,-6458161865649292),(836255040119947,2719696793371278),(-8610882487532389,-7438166041267382),(2719696793371278,4949156230888978),(-6063779124264666,-4305441243766195)]),((880,1279,3,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-5045496513541746),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,1279,4,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5091653725978681),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,1279,5,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-7866714890865092,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5278794503454584),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,1989,4,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4797859062415361),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,1989,5,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-5010079485496164),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,1989,6,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4329703756254704),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,1989,7,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4456948820414401),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]),((880,2283,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4414024832221947),(0,1359848396685639),(-6458161865649292,-4305441243766195)]),((880,5164,1,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(-10738182631390786,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]),((880,5172,0,0),[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(-10726071911560831,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-5650891632443131,-5381801554707744)]),((880,5745,0,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(-12344291638724731,-11839963420357035),(5439393586742556,8159090380113834),(-12759013356602502,-10763603109415486),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L1128S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1128S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1128S6O0.localLedger at h
  simp at h
theorem linksP880L1129S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1129S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1129S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L1129S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1129S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1129S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L1129S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1129S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1129S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L1129S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1129S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1129S5O0.localLedger at h
  simp at h
theorem linksP880L1279S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1279S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1279S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L1279S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1279S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1279S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L1279S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1279S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1279S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L1989S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1989S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1989S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L1989S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1989S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1989S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L1989S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1989S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1989S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L1989S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L1989S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L1989S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L2283S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L2283S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L2283S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L5164S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L5164S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L5164S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L5172S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L5172S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L5172S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L5745S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L5745S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L5745S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0002
