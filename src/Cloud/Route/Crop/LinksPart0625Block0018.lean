import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0018
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,3128,2,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-13669713979426793),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,3323,2,0),[(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7556743297440256),(10878787173485113,11558711371827932),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]),((625,3387,0,0),[(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,16658142859399078),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15066242033349545,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,3430,1,0),[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-5318192713570761),(2719696793371278,5439393586742556),(-12916323731298583,-8897315747288794),(0,1359848396685639),(-2152720621883098,0)]),((625,3430,3,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-4796455380483502),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]),((625,3462,0,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(2652839157010665,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12503186559913706,-10763603109415486),(1359848396685639,2039772595028458),(-4305441243766195,-2152720621883098)]),((625,3527,0,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(5443601029658431,8159090380113834),(-5381801554707744,-4843621399236970),(0,2717442471541802),(-10402911616699234,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,3527,1,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-11007542564815845,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,3527,2,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-11572404926782924,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,3527,3,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-12047624759463058,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,3527,4,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-12524692148854325,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,3675,18,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12661886205022838,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,3678,11,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12806259359285350,-8610882487532389),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3708,0,0),[(64847179393594037,66026219018932111),(328952055469322472,332489174345336692),(884279719003555,1768559438007110),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9161847101337371),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]),((625,3754,4,0),[(61310060517579817,63668139768255964),(318340698841279812,321877817717294032),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-8208365884932762,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]),((625,3754,8,0),[(61310060517579817,63668139768255964),(318340698841279812,321877817717294032),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-8208365884932762,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L3128S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3128S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3128S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L3323S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3323S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3323S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L3387S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3387S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3387S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L3430S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3430S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3430S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L3430S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3430S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3430S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L3462S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3462S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3462S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L3527S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3527S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3527S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L3527S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3527S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3527S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L3527S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3527S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3527S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L3527S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3527S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3527S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L3527S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3527S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3527S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L3675S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3675S18O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3675S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L3678S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3678S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3678S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L3708S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3708S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3708S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L3754S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3754S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3754S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L3754S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3754S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3754S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0018
