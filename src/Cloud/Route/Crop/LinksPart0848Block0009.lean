import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0009
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,2850,9,0),[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1125090700061578)]),((848,2850,10,0),[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1125736336104157)]),((848,2898,1,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,7516377611530217),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-1699810495857050,-1359848396685640),(-10225422953944712,-9687242798473938),(0,679924198342819),(-2152720621883098,-1223808883317598)]),((848,2966,0,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-925626632853308)]),((848,2990,0,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-8341792409797002),(-679924198342820,0),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-704265703968794)]),((848,2990,1,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-8341792409797002),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-643463506119590)]),((848,3034,3,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-6592090992231945),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]),((848,3052,3,0),[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-8590733022511563,-7534522176590841),(-2039772595028460,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,3052,4,0),[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-8498414994757991,-7534522176590841),(-2039772595028460,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((848,3069,2,0),[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-8578160413503825,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((848,3136,5,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(2719696793371278,3399620991714097),(-8610882487532389,-7617781844197904),(-2039772595028460,-1359848396685640),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,3158,2,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-513999788639466)]),((848,3158,3,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-594482356572309)]),((848,3161,7,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-165041433960410)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L2850S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2850S9O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2850S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L2850S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2850S10O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2850S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L2898S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2898S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2898S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L2966S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2966S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2966S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L2990S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2990S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2990S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L2990S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2990S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2990S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L3034S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3034S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3034S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L3052S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3052S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3052S1O0.localLedger at h
  simp at h
theorem linksP848L3052S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3052S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3052S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L3052S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3052S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3052S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L3069S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3069S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3069S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L3096S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3096S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3096S1O0.localLedger at h
  simp at h
theorem linksP848L3136S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3136S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3136S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L3158S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3158S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3158S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L3158S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3158S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3158S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L3161S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3161S7O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3161S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0009
