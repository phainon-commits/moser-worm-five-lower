import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0001
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,556,0,0),[(63668139768255964,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-6197169980619857,-4305441243766195),(-2889677842956984,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((593,556,1,0),[(63668139768255964,66026219018932111),(325414936593308252,328952055469322472),(7074237752028440,14148475504056880),(2039772595028458,2719696793371278),(-6271514682692549,-4305441243766195),(-3399620991714099,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((593,556,2,0),[(63668139768255964,66026219018932111),(325414936593308252,328952055469322472),(7074237752028440,14148475504056880),(2039772595028458,2719696793371278),(-6154049995771621,-4305441243766195),(-3399620991714099,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((593,634,2,0),[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-3883162846001666,-2152720621883098)]),((593,635,1,0),[(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-3733523722766863,-2152720621883098)]),((593,635,3,0),[(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-3955214675432071,-2152720621883098)]),((593,706,5,0),[(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-3713334626069316,-2152720621883098)]),((593,727,5,0),[(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1105275582277088)]),((593,734,2,0),[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6382633257306557,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((593,736,4,0),[(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1163969374924742)]),((593,781,4,0),[(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(2719696793371278,5439393586742556),(-5107974050452333,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-4303145488820146,0)]),((593,786,1,0),[(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4235077723764098,0)]),((593,819,0,0),[(63078619955586927,63668139768255964),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-6030100845963219,-5381801554707744),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((593,819,1,0),[(63078619955586927,63668139768255964),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,1359848396685639),(-5938359999537891,-5381801554707744),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((593,819,6,0),[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-6247141201509220,-5381801554707744),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((593,824,5,0),[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5876247794629078,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4060625568022335,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L556S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L556S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L556S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L556S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L556S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L556S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L556S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L556S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L556S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L634S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L634S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L634S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L635S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L635S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L635S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L635S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L635S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L635S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L706S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L706S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L706S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L727S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L727S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L727S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L734S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L734S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L734S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP593L736S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L736S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L736S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP593L781S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L781S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L781S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP593L786S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L786S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L786S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP593L819S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L819S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L819S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP593L819S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L819S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L819S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP593L819S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L819S6O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L819S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP593L824S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L824S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L824S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0001
