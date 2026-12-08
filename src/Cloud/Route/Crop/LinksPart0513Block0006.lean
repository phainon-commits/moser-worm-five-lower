import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0006
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,3865,2,0),[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-207399770039666),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3869,0,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,-316741404384698),(-5439393586742557,-2719696793371279),(-538180155470775,0)]),((513,3880,2,0),[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,-2741708586910014),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3925,0,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,5747818173523107),(-8159090380113836,-6799241983428197),(-5166014280722062,-4305441243766195),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]),((513,3962,0,0),[(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2421566784662665),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3969,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(1326419578505332,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3516863110741441),(-4079545190056918,-3399620991714099),(-538180155470775,0)]),((513,3970,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(1326419578505332,1768559438007110),(-8159090380113836,-7479166181771017),(-3800648253916954,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3541488793503903),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,3971,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(1326419578505332,1768559438007110),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3406328923215081),(-4079545190056918,-2719696793371279),(-538180155470775,0)]),((513,3973,0,0),[(60720540704910780,61310060517579817),(328952055469322472,332489174345336692),(884279719003555,1768559438007110),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2653526665054219),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,3973,1,0),[(60720540704910780,61310060517579817),(328952055469322472,332489174345336692),(884279719003555,1768559438007110),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2554742909387623),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,3974,0,0),[(60720540704910780,61310060517579817),(328952055469322472,332489174345336692),(884279719003555,1768559438007110),(-6799241983428197,-5439393586742557),(-4305441243766195,-2157642876131827),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,3974,5,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,1768559438007110),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2180489456897493),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,3983,3,0),[(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-8159090380113836,-7479166181771017),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2209976144953753),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,3991,0,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-7479166181771017,-6799241983428197),(-2421810699618486,-2152720621883098),(-10198862975142295,-9518938776799475),(-3229080932824647,-2441402799149426),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,3991,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-7479166181771017,-6799241983428197),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2358888207064714),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4011,1,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2463422879311477),(-3739583090885509,-3399620991714099),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L3865S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3865S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3865S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L3869S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3869S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3869S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L3880S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3880S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3880S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L3925S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3925S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3925S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L3962S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3962S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3962S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L3969S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3969S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3969S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L3970S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3970S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3970S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L3971S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3971S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3971S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L3973S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3973S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3973S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L3973S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3973S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3973S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L3974S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3974S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3974S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L3974S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3974S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3974S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L3983S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3983S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3983S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L3991S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3991S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3991S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L3991S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3991S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3991S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L4011S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4011S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4011S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0006
