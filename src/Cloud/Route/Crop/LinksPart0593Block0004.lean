import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0004
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,1995,1,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-6248802849627734,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((593,1999,0,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2727147908882770),(0,339962099171409),(-2152720621883098,0)]),((593,1999,1,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2371184114911346),(0,2719696793371278),(-2152720621883098,0)]),((593,1999,3,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2757771665772949),(0,2719696793371278),(-2022714310719868,0)]),((593,1999,4,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2542010332521122),(0,2719696793371278),(-2152720621883098,0)]),((593,1999,5,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2437785507928722),(0,2719696793371278),(-2152720621883098,0)]),((593,1999,6,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2205838597904096),(0,2719696793371278),(-2152720621883098,0)]),((593,2002,0,0),[(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-3265014613819479),(0,679924198342819),(-2152720621883098,0)]),((593,2002,1,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2738010591183987),(0,2719696793371278),(-2152720621883098,0)]),((593,2003,0,0),[(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(0,7074237752028440),(0,679924198342819),(-2690900777353873,-2421810699618486),(-5439393586742557,-2719696793371279),(-4305441243766195,-3023417030225353),(0,2719696793371278),(-2688760666810945,0)]),((593,2003,1,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2062662320278554),(0,2719696793371278),(-3923833593228553,0)]),((593,2003,2,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2517814113019126),(2719696793371278,5439393586742556),(-2376382349745243,0)]),((593,2003,3,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2258426230032975),(0,2719696793371278),(-4305441243766195,0)]),((593,2003,4,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2062662320278554),(0,2719696793371278),(-4305441243766195,0)]),((593,2003,5,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1115629537964398),(0,2719696793371278),(-4305441243766195,0)]),((593,2003,6,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1566146586256450),(2719696793371278,5439393586742556),(-2773839788667467,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L1995S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1995S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1995S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L1999S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1999S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1999S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L1999S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1999S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1999S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L1999S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1999S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1999S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L1999S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1999S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1999S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L1999S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1999S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1999S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L1999S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1999S6O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1999S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L2002S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2002S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2002S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L2002S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2002S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2002S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP593L2003S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP593L2003S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP593L2003S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP593L2003S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP593L2003S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP593L2003S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP593L2003S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S6O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0004
