import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0864Block0000
import Cloud.Route.Crop.Target0864
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0864Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((864,231,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-13454503886769358,-12916323731298583),(0,4842536932446698),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]),((864,231,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,4587734074169181),(-12916323731298583,-9028562169645416),(-2719696793371279,0),(-4305441243766195,-402510117416163)]),((864,231,8,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(2173758557038410,5439393586742556),(-14436093329456283,-12916323731298583),(0,3449364600678294),(-14902825498134690,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((864,231,9,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(1231158037333527,5439393586742556),(-14716367106074326,-12916323731298583),(0,4415151812992701),(-15817627639211621,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((864,310,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-8025761853577487,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]),((864,310,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8393361507834155,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]),((864,317,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8605109953674010,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]),((864,627,0,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-11901535193310563,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-679924198342820,0),(-4305441243766195,-2152720621883098)]),((864,700,0,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,7958517471031995),(0,2719696793371278),(-12331527356516852,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((864,710,2,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10242329106657890,-8610882487532389),(0,2719696793371278),(-8610882487532389,-5669335854501048),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((864,710,3,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10719356143796496,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((864,813,0,0),[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4513574560113166),(-679924198342820,0),(-2152720621883098,-1076360310941549)]),((864,873,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,1768559438007110),(8159090380113834,9518938776799473),(-10697016848492858,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292)]),((864,873,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,1768559438007110),(8159090380113834,9518938776799473),(-10697016848492858,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292)]),((864,873,2,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(8159090380113834,9518938776799473),(-10709227728378525,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292)]),((864,873,3,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(8159090380113834,9518938776799473),(-7491237179852257,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0864.rows batchQueries = true := by native_decide
theorem linksP864L231S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L231S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L231S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP864L231S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L231S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L231S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP864L231S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L231S8O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L231S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP864L231S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L231S9O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L231S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP864L310S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L310S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L310S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP864L310S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L310S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L310S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP864L317S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L317S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L317S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP864L627S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L627S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L627S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP864L700S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L700S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L700S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP864L710S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L710S2O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L710S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP864L710S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L710S3O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L710S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP864L813S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L813S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L813S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP864L873S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L873S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L873S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP864L873S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L873S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L873S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP864L873S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L873S2O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L873S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP864L873S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L873S3O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L873S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0864Block0000
