import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0017
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,2178,8,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-391396674687693),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,2178,9,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-696957622781467),(-1359848396685640,0),(0,1076360310941548)]),((515,2178,10,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-667142352096394),(-1359848396685640,0),(0,1076360310941548)]),((515,2178,11,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-2152720621883098,-685413275640651),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,2178,12,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3316703687750707,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,2178,13,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3224124811506717,-2152720621883098),(-1359848396685640,0),(0,964107549797384)]),((515,2178,14,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3505297866898355,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,2178,15,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3412730519869411,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]),((515,2179,1,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-527576159932152),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,2179,2,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-79953665192604),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,2179,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-830184908398192),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,2179,8,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-79953665192604),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,2179,9,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-514212358541878),(-1359848396685640,0),(0,1076360310941548)]),((515,2179,10,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-482421268628285),(-1359848396685640,0),(0,1076360310941548)]),((515,2179,11,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-2152720621883098,-376774027129577),(-4079545190056918,-2719696793371279),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L2178S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2178S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2178S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L2178S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2178S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2178S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L2178S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2178S10O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2178S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L2178S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2178S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2178S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L2178S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2178S12O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2178S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L2178S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2178S13O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2178S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L2178S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2178S14O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2178S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L2178S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2178S15O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2178S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L2178S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2178S16O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2178S16O0.localLedger at h
  simp at h
theorem linksP515L2179S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L2179S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L2179S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L2179S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L2179S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L2179S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S10O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L2179S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0017
