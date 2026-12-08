import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0007
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,2114,2,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-8092374775809909,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((593,2114,3,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-7493791621560902,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((593,2114,4,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-7746801686898755,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((593,2114,5,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-7581539036124648,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((593,2117,0,0),[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-2250421351911302),(0,679924198342819),(-2152720621883098,0)]),((593,2117,1,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-2843052548892777),(0,679924198342819),(-2152720621883098,0)]),((593,2121,0,0),[(62489100142917890,63078619955586927),(336026293221350912,339563412097365133),(0,7074237752028440),(2039772595028458,2379734694199868),(-3229080932824647,-2959990855089260),(-2719696793371279,0),(-4305441243766195,-3012417438495463),(0,2719696793371278),(-2152720621883098,0)]),((593,2121,1,0),[(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(0,7074237752028440),(2039772595028458,2379734694199868),(-3229080932824647,-2959990855089260),(-2719696793371279,0),(-4305441243766195,-3509888656214510),(0,2719696793371278),(-2152720621883098,0)]),((593,2121,2,0),[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(2039772595028458,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2496745913674316),(0,2719696793371278),(-2152720621883098,0)]),((593,2121,3,0),[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(2039772595028458,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2318194401407735),(0,2719696793371278),(-2152720621883098,0)]),((593,2121,4,0),[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(2039772595028458,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2397769043655699),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((593,2125,0,0),[(63668139768255964,64847179393594037),(318340698841279812,325414936593308252),(0,14148475504056880),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-7838924438572484,-4644053569093284),(0,5439393586742556),(-4305441243766195,0)]),((593,2125,1,0),[(63668139768255964,64847179393594037),(311266461089251372,318340698841279812),(0,14148475504056880),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-5439393586742557,-151325270935290),(-8543572047789680,-5592708367849234),(0,5439393586742556),(-4305441243766195,0)]),((593,2125,2,0),[(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,-223443393352210)]),((593,2125,4,0),[(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-1297334290546079),(0,5439393586742556),(-4305441243766195,0)]),((593,2162,0,0),[(61310060517579817,62489100142917890),(318340698841279812,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(-7612362392550312,-5439393586742557),(-6701943514918708,-5162244227401997),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L2114S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2114S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2114S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L2114S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2114S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2114S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L2114S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2114S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2114S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L2114S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2114S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2114S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L2117S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2117S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2117S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L2117S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2117S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2117S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L2121S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2121S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2121S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L2121S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2121S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2121S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L2121S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2121S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2121S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP593L2121S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2121S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2121S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP593L2121S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2121S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2121S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP593L2125S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2125S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2125S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP593L2125S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2125S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2125S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP593L2125S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2125S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2125S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP593L2125S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2125S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2125S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP593L2162S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2162S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2162S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0007
