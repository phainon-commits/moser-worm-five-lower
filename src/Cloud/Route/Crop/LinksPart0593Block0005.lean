import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0005
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,2003,7,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-929146646322061),(0,2719696793371278),(-4305441243766195,0)]),((593,2003,8,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-1390597713933429),(2719696793371278,5439393586742556),(-2773839788667467,0)]),((593,2003,9,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1115629537964398),(0,2719696793371278),(-4305441243766195,0)]),((593,2003,10,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1115608641262127),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((593,2003,11,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-929146646322061),(0,2719696793371278),(-4305441243766195,0)]),((593,2003,12,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-929127911347611),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((593,2011,0,0),[(63668139768255964,64257659580925000),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-3111972930994205),(0,2719696793371278),(-2152720621883098,0)]),((593,2011,1,0),[(63668139768255964,64257659580925000),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-3047056244525435),(0,2719696793371278),(-2152720621883098,0)]),((593,2011,2,0),[(63668139768255964,64257659580925000),(336026293221350912,339563412097365133),(0,3537118876014220),(0,339962099171409),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-3180932048488502),(0,1885866131002737),(-1123633695510132,0)]),((593,2011,3,0),[(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(0,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2867250209546653),(0,2719696793371278),(-2152720621883098,0)]),((593,2011,4,0),[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2360280359781527),(0,2719696793371278),(-2152720621883098,0)]),((593,2011,5,0),[(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-3068512113726169),(0,2719696793371278),(-2152720621883098,0)]),((593,2011,6,0),[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2478131275406498),(0,2719696793371278),(-2152720621883098,0)]),((593,2011,7,0),[(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2867250209546653),(0,2719696793371278),(-2152720621883098,0)]),((593,2011,8,0),[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2360280359781527),(0,2719696793371278),(-2152720621883098,0)]),((593,2012,0,0),[(65436699206263074,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,339962099171409),(-3229080932824647,-2959990855089260),(-5374819894421408,-2719696793371279),(-4305441243766195,-3553198873111007),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L2003S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S7O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L2003S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S8O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L2003S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S9O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L2003S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S10O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L2003S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S11O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L2003S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2003S12O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2003S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L2011S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2011S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2011S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L2011S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2011S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2011S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L2011S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2011S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2011S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP593L2011S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2011S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2011S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP593L2011S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2011S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2011S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP593L2011S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2011S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2011S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP593L2011S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2011S6O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2011S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP593L2011S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2011S7O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2011S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP593L2011S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2011S8O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2011S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP593L2012S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2012S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2012S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0005
