import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0832Block0006
import Cloud.Route.Crop.Target0832
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0832Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((832,4477,38,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(0,2719696793371278),(-8510978236278504,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((832,4477,39,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(0,2719696793371278),(-7922664009755841,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((832,4477,40,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(0,2719696793371278),(-8505851338462705,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((832,4477,50,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(0,2719696793371278),(-8479185705213029,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((832,4477,52,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(0,2719696793371278),(-8523392318579358,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((832,4674,0,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(1699810495857048,2039772595028458),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6215993585910385,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((832,4674,1,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6234374036997580,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((832,4674,2,0),[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(1699810495857048,2039772595028458),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6249653849813322,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((832,4674,3,0),[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6273231815158473,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((832,4674,4,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,7074237752028440),(1699810495857048,2039772595028458),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6327478933678046,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((832,4674,5,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6345445053599523,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((832,4680,0,0),[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(2039772595028458,2379734694199868),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6224982770766617,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((832,4680,1,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,7074237752028440),(2379734694199868,2719696793371278),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6290121394625023,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((832,4680,2,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,7074237752028440),(2039772595028458,2379734694199868),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6308439155605404,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((832,4713,0,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6294085282873049,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((832,4713,1,0),[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6298665984126040,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0832.rows batchQueries = true := by native_decide
theorem linksP832L4477S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4477S38O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4477S38O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP832L4477S39O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4477S39O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4477S39O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP832L4477S40O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4477S40O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4477S40O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP832L4477S50O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4477S50O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4477S50O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP832L4477S52O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4477S52O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4477S52O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP832L4674S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4674S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4674S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP832L4674S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4674S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4674S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP832L4674S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4674S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4674S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP832L4674S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4674S3O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4674S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP832L4674S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4674S4O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4674S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP832L4674S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4674S5O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4674S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP832L4680S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4680S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4680S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP832L4680S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4680S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4680S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP832L4680S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4680S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4680S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP832L4713S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4713S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4713S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP832L4713S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4713S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4713S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0832Block0006
