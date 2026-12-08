import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0011
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,4350,4,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-3301990968200043,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3540050523926906),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]),((513,4350,5,0),[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-4199345083456630,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2457454348797315),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]),((513,4350,6,0),[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-4028069947035999,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2639522992228888),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]),((513,4402,2,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-8159090380113836,-7479166181771017),(-2640764544574162,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2319174384686650),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]),((513,4403,2,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-7479166181771017,-6799241983428197),(-2746082482868117,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2182633170320121),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]),((513,4403,4,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-7479166181771017,-6799241983428197),(-2491490032765191,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2484284993937337),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]),((513,4418,1,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-7479166181771017,-6799241983428197),(-2533003133266382,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2449574130313327),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]),((513,4423,9,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-3914798291512137,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2759821704323328),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((513,4423,10,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-3816944799384572,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2934661529921016),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((513,4443,0,0),[(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-2152720621883098,-493046881445118),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4452,0,0),[(61310060517579817,62489100142917890),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-7649147231356722,-7479166181771017),(-2152720621883098,-1614540466412324),(-10198862975142295,-9518938776799475),(-3229080932824647,-2161272417143518),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4452,1,0),[(61310060517579817,62489100142917890),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-7649147231356722,-7479166181771017),(-2152720621883098,-1614540466412324),(-10878787173485114,-10198862975142295),(-3229080932824647,-2373247844404592),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4464,5,0),[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1165141031403798),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4476,3,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2219241310395150),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((513,4476,4,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4225518563339027,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2194153738454905),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((513,4507,4,0),[(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2233005031432335),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L4350S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4350S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4350S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L4350S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4350S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4350S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L4350S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4350S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4350S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L4402S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4402S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4402S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L4403S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4403S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4403S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L4403S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4403S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4403S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L4418S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4418S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4418S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L4423S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4423S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4423S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L4423S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4423S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4423S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L4443S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4443S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4443S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L4452S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4452S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4452S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L4452S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4452S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4452S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L4464S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4464S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4464S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L4476S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4476S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4476S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L4476S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4476S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4476S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L4507S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4507S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4507S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0011
