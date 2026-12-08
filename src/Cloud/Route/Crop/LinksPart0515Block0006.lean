import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0006
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1488,14,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-509722449857375),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1488,16,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-723667931739446),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1488,17,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-166369455418529),(-2719696793371279,0),(0,2152720621883097)]),((515,1488,18,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-723667931739446),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1488,19,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-166369455418529),(-2719696793371279,0),(0,2152720621883097)]),((515,1488,20,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-389461928287775),(-2719696793371279,0),(0,2152720621883097)]),((515,1508,0,0),[(60720540704910780,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2199532117273896),(-3399620991714099,-2719696793371279),(1076360310941548,1614540466412322)]),((515,1527,0,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2593169062560229),(-3399620991714099,-2719696793371279),(0,269090077735387)]),((515,1527,1,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2242984287630647),(-3399620991714099,-2719696793371279),(0,538180155470774)]),((515,1527,3,0),[(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2264701005321798),(-3399620991714099,-2719696793371279),(0,538180155470774)]),((515,1536,1,0),[(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2203742442493532),(-2719696793371279,-1359848396685640),(0,269090077735387)]),((515,1540,1,0),[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2446398552144076),(-2719696793371279,-1359848396685640),(538180155470774,807270233206161)]),((515,1545,1,0),[(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2312941402802370),(-2719696793371279,-1359848396685640),(0,269090077735387)]),((515,1548,0,0),[(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2346649224717372),(-2719696793371279,-1359848396685640),(538180155470774,807270233206161)]),((515,1548,1,0),[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2687371396397893),(-2719696793371279,-1359848396685640),(538180155470774,807270233206161)]),((515,1552,1,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2812485717501888),(-2719696793371279,-1359848396685640),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1488S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S14O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1488S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S16O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1488S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S17O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1488S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S18O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1488S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S19O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1488S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1488S20O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1488S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1508S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1508S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1508S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1527S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1527S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1527S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1527S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1527S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1527S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1527S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1527S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1527S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1536S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1536S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1536S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1540S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1540S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1540S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1545S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1545S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1545S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1548S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1548S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1548S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1548S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1548S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1548S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L1552S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1552S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1552S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0006
