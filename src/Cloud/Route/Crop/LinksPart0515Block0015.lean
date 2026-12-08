import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0015
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,2087,4,0),[(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-13598483966856393,-12238635570170754),(-2152720621883098,-442452362367327),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,2087,5,0),[(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-100844602856080),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,2122,3,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-2015462434455891,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-674332979405439),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,2147,12,0),[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1115893268758576),(-3399620991714099,-2719696793371279),(0,1076360310941548)]),((515,2153,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1139502218869163),(-2719696793371279,-2039772595028460),(0,538180155470774)]),((515,2153,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1240064355956615),(-2719696793371279,-2039772595028460),(0,538180155470774)]),((515,2154,2,0),[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1317638679394086),(-2719696793371279,-2039772595028460),(0,538180155470774)]),((515,2154,6,0),[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1277039989761237),(-2719696793371279,-2039772595028460),(0,538180155470774)]),((515,2173,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-222131945140720),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,2177,0,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6629260933842492),(-1076360310941549,-941815272073856),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1000221374777313)]),((515,2177,1,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-3824221895806462,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,2177,2,0),[(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4012576123165963,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,2177,3,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-532001937357962),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,2177,4,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-155697005165572),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,2177,5,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-456709677923671),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,2177,6,0),[(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1204244525960361),(-4079545190056918,-2719696793371279),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L2087S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2087S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2087S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L2087S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2087S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2087S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L2122S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2122S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2122S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L2147S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2147S12O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2147S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L2153S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2153S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2153S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L2153S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2153S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2153S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L2154S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2154S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2154S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L2154S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2154S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2154S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L2173S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2173S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2173S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L2177S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2177S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2177S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L2177S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2177S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2177S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L2177S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2177S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2177S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L2177S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2177S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2177S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L2177S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2177S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2177S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L2177S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2177S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2177S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L2177S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2177S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2177S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0015
