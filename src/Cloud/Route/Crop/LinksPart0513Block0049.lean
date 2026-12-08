import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0049
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0049
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,9656,7,0),[(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2170224852626790),(-2719696793371279,0),(-2152720621883098,0)]),((513,9657,0,0),[(61310060517579817,61899580330248853),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-4305441243766195,-2973427794937481),(-2719696793371279,0),(-2152720621883098,0)]),((513,9657,1,0),[(61310060517579817,61899580330248853),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-4305441243766195,-3027273552658263),(-2719696793371279,0),(-2152720621883098,0)]),((513,9724,2,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2437750199707644),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((513,9861,0,0),[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,7958517471031995),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-13598483966856393,-12238635570170754),(-4305441243766195,-2375258971854191),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,9959,3,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-2719696793371279,0),(-3920437518821546,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((513,9959,9,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-2719696793371279,0),(-3920437518821546,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((513,9973,1,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2308269188404950),(-1359848396685640,0),(-1076360310941549,0)]),((513,9973,2,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2225184620751398),(-1359848396685640,0),(-1076360310941549,0)]),((513,9973,3,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1102012814419050),(-1359848396685640,0),(-1076360310941549,0)]),((513,9973,4,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1018928967341439),(-1359848396685640,0),(-1076360310941549,0)]),((513,9973,7,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-935845120263827),(-1359848396685640,0),(-1076360310941549,0)]),((513,10143,2,0),[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-13598483966856393,-12238635570170754),(-6458161865649292,-4631192729709395),(-2719696793371279,0),(-2152720621883098,0)]),((513,10169,15,0),[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-4310522745297748),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,10169,25,0),[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-8610882487532389,-6860686394584262),(-2719696793371279,0),(-2152720621883098,0)]),((513,10199,3,0),[(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(-1359848396685640,-679924198342820),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5406997213039044),(-1359848396685640,0),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L9656S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9656S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9656S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L9657S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9657S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9657S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L9657S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9657S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9657S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L9724S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9724S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9724S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L9861S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9861S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9861S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L9959S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9959S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9959S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L9959S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9959S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9959S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L9973S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9973S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9973S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L9973S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9973S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9973S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L9973S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9973S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9973S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L9973S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9973S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9973S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L9973S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9973S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9973S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L10143S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10143S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10143S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L10169S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10169S15O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10169S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L10169S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10169S25O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10169S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L10199S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10199S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10199S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0049
