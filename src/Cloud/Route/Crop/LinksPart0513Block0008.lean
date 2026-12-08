import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0008
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,4070,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2239992456326193),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4070,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2321509771309420),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4076,0,0),[(58362461454234633,58951981266903670),(311266461089251372,314803579965265592),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-2835340224602897),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4083,0,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-11218749272656524,-10878787173485114),(-2152720621883098,-1305346374427156),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,4089,0,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-11218749272656524,-10878787173485114),(-2152720621883098,-1215010651085567),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,4096,1,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-2152720621883098,-507149993750221),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4107,2,0),[(58362461454234633,58951981266903670),(318340698841279812,321877817717294032),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2206302648809700),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4107,6,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-104338675590979),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4146,2,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1454813280012209),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4161,1,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1454811838860328),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4164,0,0),[(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-1883630544147711,-1614540466412324),(-8159090380113836,-7479166181771017),(-3229080932824647,-2205303209980394),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4171,3,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1922281877301685,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-4079545190056918,-3399620991714099),(-1076360310941549,-538180155470775)]),((513,4173,2,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2099078066577503,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-4079545190056918,-3399620991714099),(-538180155470775,0)]),((513,4179,2,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1342688060809491),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4183,2,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1183807551139324),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4183,3,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1466345377362039),(-3399620991714099,-2719696793371279),(-538180155470775,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L4070S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4070S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4070S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L4070S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4070S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4070S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L4076S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4076S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4076S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L4083S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4083S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4083S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L4089S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4089S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4089S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L4096S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4096S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4096S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L4107S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4107S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4107S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L4107S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4107S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4107S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L4146S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4146S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4146S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L4161S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4161S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4161S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L4164S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4164S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4164S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L4171S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4171S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4171S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L4173S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4173S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4173S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L4179S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4179S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4179S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L4183S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4183S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4183S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L4183S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4183S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4183S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0008
