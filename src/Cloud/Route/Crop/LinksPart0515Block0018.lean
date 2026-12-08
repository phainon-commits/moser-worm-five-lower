import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0018
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,2179,12,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3942435261129444,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,2179,13,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3634182961898354,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]),((515,2179,14,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-4130676358066306,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,2179,15,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3822490351821731,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]),((515,2179,16,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-6799241983428197,-5439393586742557),(-3523323794622883,-2261281151908758),(-2719696793371279,-1359848396685640),(0,1075082729799257)]),((515,2179,17,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-2152720621883098,-376774027129577),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,2179,18,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-2152720621883098,-472096135978590),(-1359848396685640,0),(0,1076360310941548)]),((515,2182,0,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1076360310941549,-807270233206162),(-9518938776799475,-8159090380113836),(-2152720621883098,-404104751972222),(-5439393586742557,-2719696793371279),(0,538180155470774)]),((515,2182,1,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-2152720621883098,-154410777111995),(-5439393586742557,-2719696793371279),(0,538180155470774)]),((515,2182,7,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-235230574584934),(-5439393586742557,-2719696793371279),(0,1076360310941548)]),((515,2182,11,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-213639237107410),(-2719696793371279,0),(0,1076360310941548)]),((515,2194,0,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-1076360310941549,-807270233206162),(-9518938776799475,-8159090380113836),(-2152720621883098,-223083105382021),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,2194,5,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-1076360310941549,0),(-6799241983428197,-5439393586742557),(-2152720621883098,-10854035389933),(-2719696793371279,0),(0,1076360310941548)]),((515,2266,1,0),[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2106309046139209,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]),((515,2326,2,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-831593634361634),(-2719696793371279,0),(0,1076360310941548)]),((515,2326,4,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-1061846470350429),(-5439393586742557,-2719696793371279),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L2179S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S12O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L2179S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S13O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L2179S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S14O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L2179S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S15O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L2179S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S16O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L2179S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S17O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L2179S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2179S18O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2179S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L2182S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2182S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2182S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L2182S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2182S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2182S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L2182S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2182S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2182S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L2182S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2182S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2182S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L2194S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2194S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2194S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L2194S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2194S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2194S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L2266S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2266S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2266S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L2326S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2326S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2326S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L2326S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2326S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2326S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0018
