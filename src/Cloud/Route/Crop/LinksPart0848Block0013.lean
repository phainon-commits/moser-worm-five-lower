import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0013
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,3903,1,0),[(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7112664595175493,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1326874301221928)]),((848,3917,1,0),[(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8515610818999202,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,3935,0,0),[(68384298269608258,68973818082277294),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8324885176219912,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]),((848,3935,2,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7943410111655301,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-449890147223922)]),((848,3965,0,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,1359848396685639),(-8343760662978148,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-8341792409797002),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((848,3965,2,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(0,1359848396685639),(-8465713096855758,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]),((848,3966,0,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-7764213683922080,-6458161865649292),(-3739583090885509,-3399620991714099),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4029547127713776,-2152720621883098)]),((848,3966,1,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8352961697160851,-6458161865649292),(-3739583090885509,-3399620991714099),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((848,3966,2,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-8486404434983749,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]),((848,3966,5,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-8527902403390192,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]),((848,3980,0,0),[(64847179393594037,66026219018932111),(339563412097365133,341331971535372243),(0,3537118876014220),(0,1359848396685639),(-7575586358281175,-6458161865649292),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4039898921673265,-2152720621883098)]),((848,3980,1,0),[(64847179393594037,66026219018932111),(339563412097365133,341331971535372243),(0,3537118876014220),(0,1359848396685639),(-8231857381165067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((848,4029,1,0),[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-510448790405277)]),((848,4029,2,0),[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-810224234273746)]),((848,4030,6,0),[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-38631517315613)]),((848,4031,3,0),[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-320033715856291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L3903S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3903S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3903S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L3917S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3917S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3917S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L3935S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3935S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3935S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L3935S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3935S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3935S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L3965S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3965S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3965S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L3965S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3965S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3965S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L3966S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3966S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3966S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L3966S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3966S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3966S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L3966S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3966S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3966S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L3966S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3966S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3966S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L3980S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3980S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3980S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L3980S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3980S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3980S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L4029S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4029S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4029S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L4029S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4029S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4029S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L4030S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4030S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4030S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP848L4031S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4031S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4031S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0013
