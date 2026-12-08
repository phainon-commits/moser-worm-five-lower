import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0832Block0002
import Cloud.Route.Crop.Target0832
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0832Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((832,908,9,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4857653895099914),(-2719696793371279,0),(-2152720621883098,0)]),((832,908,10,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4640308015355193),(-2719696793371279,0),(-2152720621883098,0)]),((832,908,11,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]),((832,908,12,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]),((832,908,13,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]),((832,1554,0,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,7958517471031995),(0,5439393586742556),(-12331527356516852,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,1554,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(0,5439393586742556),(-12331527356516852,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,1571,0,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4474244804711324),(-1359848396685640,0),(-2152720621883098,0)]),((832,1571,1,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4512848940141204),(-1359848396685640,0),(-2152720621883098,0)]),((832,1599,0,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(2719696793371278,5439393586742556),(-9960427548990530,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,1599,1,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10660699100521802,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,2461,0,0),[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(2719696793371278,5439393586742556),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-11934609628973972,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,2461,3,0),[(66026219018932111,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(0,4185586406451028),(-12777310220880612,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-9471922457697621),(-1359848396685640,0),(-2152720621883098,0)]),((832,2493,0,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(1359848396685639,2719696793371278),(-12423242262208327,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-2039772595028460,-1359848396685640),(-4305441243766195,-2152720621883098)]),((832,2493,1,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-11363379537421762,-10763603109415486),(-2719696793371279,0),(-10763603109415486,-8936446623731090),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((832,2493,4,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-12348965294274031,-10763603109415486),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0832.rows batchQueries = true := by native_decide
theorem linksP832L908S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S9O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP832L908S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S10O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP832L908S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S11O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP832L908S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S12O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP832L908S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S13O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP832L1554S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L1554S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L1554S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP832L1554S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L1554S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L1554S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP832L1571S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L1571S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L1571S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP832L1571S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L1571S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L1571S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP832L1599S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L1599S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L1599S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP832L1599S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L1599S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L1599S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP832L2461S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L2461S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L2461S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP832L2461S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L2461S3O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L2461S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP832L2493S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L2493S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L2493S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP832L2493S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L2493S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L2493S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP832L2493S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L2493S4O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L2493S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0832Block0002
