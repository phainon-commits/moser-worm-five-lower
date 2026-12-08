import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0047
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0047
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,9636,10,0),[(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-4160010284023206,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9636,11,0),[(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2333665166847678),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9636,13,0),[(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2333665166847678),(-1359848396685640,0),(-1076360310941549,0)]),((513,9638,0,0),[(61604820423914335,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2155692277061221),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9638,2,0),[(61604820423914335,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2429898804261271),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9638,3,0),[(61310060517579817,61604820423914335),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2327728341674893),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9642,0,0),[(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-2018175583015405),(-8159090380113836,-6799241983428197),(-3229080932824647,-2388972252575549),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9643,0,0),[(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-2018175583015405),(-8159090380113836,-6799241983428197),(-3229080932824647,-2469248015213503),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9644,0,0),[(61310060517579817,61899580330248853),(325414936593308252,328952055469322472),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1345450388676937),(-10878787173485114,-8159090380113836),(-4305441243766195,-2177755591779694),(-2719696793371279,-1359848396685640),(-1856604262639875,0)]),((513,9644,11,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-376485076177485),(-2719696793371279,0),(-2152720621883098,0)]),((513,9644,12,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-376485076177485),(-2719696793371279,0),(-2152720621883098,0)]),((513,9646,0,0),[(63668139768255964,64847179393594037),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-5439393586742557),(-4305441243766195,-2337814243112382),(-2719696793371279,0),(-2152720621883098,0)]),((513,9646,3,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-480332318977125),(-2719696793371279,0),(-2152720621883098,0)]),((513,9652,0,0),[(61310060517579817,61604820423914335),(334257733783343802,336026293221350912),(0,3537118876014220),(-3739583090885509,-3569602041299804),(-2152720621883098,-2018175583015405),(-8159090380113836,-6799241983428197),(-3229080932824647,-2372553209198067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9652,2,0),[(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(0,3537118876014220),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-950322932057929,0)]),((513,9652,9,0),[(61310060517579817,61899580330248853),(336026293221350912,339563412097365133),(0,3537118876014220),(-3739583090885509,-3399620991714099),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2270993795009130),(-2719696793371279,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L9636S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9636S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9636S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L9636S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9636S11O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9636S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L9636S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9636S13O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9636S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L9638S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9638S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9638S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L9638S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9638S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9638S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L9638S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9638S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9638S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L9642S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9642S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9642S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L9643S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9643S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9643S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L9644S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9644S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9644S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L9644S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9644S11O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9644S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L9644S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9644S12O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9644S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L9646S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9646S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9646S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L9646S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9646S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9646S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L9652S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9652S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9652S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L9652S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9652S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9652S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L9652S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9652S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9652S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0047
