import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0058
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0058
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,9562,4,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(0,2719696793371278),(-4305441243766195,-613013408031043),(0,5439393586742556),(-4305441243766195,0)]),((625,9562,5,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,-450829057674236),(0,5439393586742556),(-4305441243766195,0)]),((625,9562,6,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(0,2719696793371278),(-4305441243766195,-613017731486685),(0,5439393586742556),(-4305441243766195,0)]),((625,9564,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(4079545190056917,5439393586742556),(-2690900777353873,-2152720621883098),(0,2589692283647900),(-4305441243766195,-2838280174439645),(2719696793371278,5439393586742556),(-1849798422882993,0)]),((625,9564,1,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(4079545190056917,5439393586742556),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,-2521184967268220),(0,2719696793371278),(-3500719327373185,0)]),((625,9564,6,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(0,5439393586742556),(-4305441243766195,0)]),((625,9573,2,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,3537118876014220),(4079545190056917,5439393586742556),(-3779063401622893,-2152720621883098),(0,2719696793371278),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-1076360310941549,0)]),((625,9608,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-7487918207070870,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((625,9608,1,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-7942033091033236,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((625,9608,2,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8578292999476855,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((625,9608,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8589246474346561,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((625,9608,4,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-1619600350665666),(0,5439393586742556),(-4305441243766195,0)]),((625,9608,5,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1669230739135229),(0,5439393586742556),(-4305441243766195,0)]),((625,9608,6,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-505646872338590),(0,5439393586742556),(-4305441243766195,0)]),((625,9608,7,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1422408259397412),(0,5439393586742556),(-4305441243766195,0)]),((625,9608,8,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-505654798673934),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L9562S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9562S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9562S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L9562S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9562S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9562S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L9562S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9562S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9562S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L9564S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9564S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9564S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L9564S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9564S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9564S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L9564S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9564S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9564S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L9573S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9573S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9573S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L9608S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9608S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9608S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L9608S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9608S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9608S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L9608S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9608S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9608S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L9608S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9608S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9608S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L9608S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9608S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9608S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L9608S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9608S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9608S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L9608S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9608S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9608S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L9608S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9608S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9608S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L9608S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9608S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9608S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0058
