import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0013
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,4680,2,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,-2511089698343506),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4683,1,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-1217156526236017),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4683,2,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,-1072163676664779),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4716,1,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2352156586629691),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4720,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2454594382889950),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4728,2,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-3095495520965552),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4738,0,0),[(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-3739040452166406,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]),((513,4738,1,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4016197737842310,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-946452718682150),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((513,4738,4,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8247800123845958,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((513,4738,5,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8509498173296965,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((513,4750,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2240896058555428),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4750,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2322412652962715),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4754,0,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3978682392658343,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4754,1,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4193158218432534,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,4772,0,0),[(58951981266903670,60131020892241743),(330720614907329582,332489174345336692),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2285540061517567),(-2889677842956984,-2719696793371279),(-1076360310941549,0)]),((513,4775,0,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(1768559438007110,3537118876014220),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2651684152374669),(-2889677842956984,-2719696793371279),(-538180155470775,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L4680S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4680S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4680S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L4683S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4683S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4683S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L4683S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4683S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4683S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L4716S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4716S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4716S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L4720S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4720S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4720S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L4728S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4728S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4728S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L4738S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4738S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4738S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L4738S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4738S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4738S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L4738S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4738S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4738S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L4738S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4738S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4738S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L4750S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4750S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4750S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L4750S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4750S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4750S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L4754S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4754S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4754S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L4754S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4754S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4754S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L4772S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4772S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4772S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L4775S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4775S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4775S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0013
