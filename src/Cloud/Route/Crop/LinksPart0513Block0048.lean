import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0048
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0048
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,9652,13,0),[(61310060517579817,61899580330248853),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2270993795009130),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9653,0,0),[(61899580330248853,62194340236583371),(334257733783343802,336026293221350912),(0,3537118876014220),(-3569602041299804,-3399620991714099),(-2152720621883098,-2018175583015405),(-6799241983428197,-5439393586742557),(-3229080932824647,-2518431646600031),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9653,1,0),[(61899580330248853,62194340236583371),(334257733783343802,336026293221350912),(0,3537118876014220),(-3739583090885509,-3569602041299804),(-2152720621883098,-2018175583015405),(-6799241983428197,-5439393586742557),(-3229080932824647,-2491284668622182),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9653,3,0),[(61899580330248853,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2241798940208723),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9653,4,0),[(61899580330248853,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2241798940208723),(-1359848396685640,0),(-1076360310941549,0)]),((513,9653,8,0),[(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2221031221031052),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9653,9,0),[(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-8117029281609986,-6799241983428197),(-4244435122925864,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9653,12,0),[(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2221031221031052),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9653,13,0),[(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2221031221031052),(-1359848396685640,0),(-1076360310941549,0)]),((513,9656,0,0),[(62489100142917890,63078619955586927),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-4305441243766195,-3487844076470487),(-1359848396685640,0),(-1895360439593175,0)]),((513,9656,1,0),[(62489100142917890,63078619955586927),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-4079545190056918,-3739583090885509),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-4305441243766195,-3435641231893769),(-1359848396685640,0),(-1852370878990147,0)]),((513,9656,2,0),[(62489100142917890,63078619955586927),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-4305441243766195,-3487844076470487),(-2719696793371279,-1359848396685640),(-2040918941277610,0)]),((513,9656,3,0),[(62489100142917890,63078619955586927),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-4079545190056918,-3739583090885509),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-4305441243766195,-3435641231893769),(-2719696793371279,-1359848396685640),(-2031013183825216,0)]),((513,9656,4,0),[(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2298605544468524),(-2719696793371279,0),(-2152720621883098,0)]),((513,9656,5,0),[(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2170224852626790),(-2719696793371279,0),(-2152720621883098,0)]),((513,9656,6,0),[(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2298605544468524),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L9652S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9652S13O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9652S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L9653S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9653S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9653S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L9653S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9653S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9653S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L9653S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9653S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9653S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L9653S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9653S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9653S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L9653S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9653S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9653S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L9653S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9653S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9653S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L9653S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9653S12O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9653S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L9653S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9653S13O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9653S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L9656S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9656S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9656S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L9656S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9656S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9656S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L9656S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9656S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9656S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L9656S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9656S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9656S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L9656S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9656S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9656S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L9656S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9656S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9656S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L9656S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9656S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9656S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0048
