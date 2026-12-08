import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0014
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,4040,0,0),[(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-6189071787913905),(0,1359848396685639),(-2152720621883098,-1728661680969)]),((848,4055,5,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(0,1359848396685639),(-5815118455302942,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,4066,5,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-6248255932488987,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,0)]),((848,4213,0,0),[(68384298269608258,69563337894946331),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-7905249851004695,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((848,4231,0,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6206819933613416,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((848,4231,1,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6290331082223673,-4403554863808236),(0,2719696793371278),(-2152720621883098,0)]),((848,4253,0,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2504590823937227,0),(-5923999641622072,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((848,4253,1,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((848,4253,2,0),[(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6118055065821855,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((848,4253,3,0),[(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((848,4253,4,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6216919525993772,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((848,4253,5,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6294085282873049,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((848,4253,6,0),[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6298665984126040,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((848,4253,7,0),[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6328238420719206,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((848,4256,2,0),[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-7820202434489550,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((848,4271,0,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-679924198342820,0),(-8322379013099273,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L4040S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4040S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4040S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L4055S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4055S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4055S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L4066S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4066S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4066S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L4213S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4213S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4213S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L4231S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4231S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4231S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L4231S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4231S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4231S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L4253S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4253S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4253S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L4253S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4253S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4253S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L4253S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4253S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4253S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L4253S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4253S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4253S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L4253S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4253S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4253S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L4253S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4253S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4253S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L4253S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4253S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4253S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L4253S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4253S7O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4253S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L4256S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4256S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4256S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP848L4271S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4271S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4271S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0014
