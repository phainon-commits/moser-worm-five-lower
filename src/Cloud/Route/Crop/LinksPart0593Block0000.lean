import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0000
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,84,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(1610453359678491,5439393586742556),(-6716060318166678,-4305441243766195),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((593,84,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(852436293437104,5439393586742556),(-7193240117404645,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]),((593,84,2,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-5927096677013822,-4305441243766195),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((593,84,3,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-6323894068374659,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]),((593,137,1,0),[(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(8159090380113834,8499052479285243),(-5197195042814155,-4305441243766195),(-339962099171410,0),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((593,285,0,0),[(56593902016227524,61310060517579817),(339121272237863355,339563412097365133),(3537118876014220,7074237752028440),(169922615380539,2719696793371278),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]),((593,298,5,0),[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6996342021120067,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-10568687317542)]),((593,298,6,0),[(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6996342021120067,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7547594144725260),(0,2719696793371278),(-2152720621883098,-617995470082825)]),((593,302,5,0),[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-6996342021120067,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-243644019264803)]),((593,356,3,0),[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-508805156685272)]),((593,364,0,0),[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-6727251943384680,-6458161865649292),(-1019886297514230,-679924198342820),(-7534522176590841,-7265432098855454),(0,1359848396685639),(-2152720621883098,-1137642412367044)]),((593,384,5,0),[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-312236363605447)]),((593,384,6,0),[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-499158085995474)]),((593,433,0,0),[(66026219018932111,66615738831601147),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(5439393586742556,5779355685913965),(-6996342021120067,-6458161865649292),(-339962099171410,0),(-7534522176590841,-7265432098855454),(0,679924198342819),(-2152720621883098,-1082441251302409)]),((593,484,1,0),[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,679924198342819),(-6458161865649292,-4606931658372765),(-4079545190056918,-3399620991714099),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L84S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L84S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L84S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L84S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L84S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L84S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L84S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L84S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L84S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L84S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L84S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L84S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L93S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L93S6O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L93S6O0.localLedger at h
  simp at h
theorem linksP593L137S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L137S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L137S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L285S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L285S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L285S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L298S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L298S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L298S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L298S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L298S6O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L298S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L302S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L302S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L302S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP593L356S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L356S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L356S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP593L364S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L364S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L364S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP593L384S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L384S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L384S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP593L384S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L384S6O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L384S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP593L433S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L433S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L433S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP593L484S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L484S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L484S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0000
