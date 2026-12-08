import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0009
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,4184,3,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1090295529052543),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4187,4,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1086067910010338),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,4188,3,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2111413606100855,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,-538180155470775)]),((513,4189,2,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2084239246237272,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-4079545190056918,-3399620991714099),(-538180155470775,0)]),((513,4189,3,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-1937181946596848,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1114081020268523),(-4079545190056918,-3399620991714099),(-538180155470775,0)]),((513,4192,2,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1131096700524639),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4192,3,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1306578559285205),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4197,0,0),[(59541501079572706,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,3979258735515997),(-6119317785085377,-5439393586742557),(-1948156318168824,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4197,3,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1765818899911490,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4197,4,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1696139927052754,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4197,6,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1383497879192873,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1428893442860826),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4197,11,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2016510151873202,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4201,2,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1609310526237051,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1160207247940021),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,4207,0,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-3849096177268355,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4207,2,0),[(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-31906382064054),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4208,2,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-237187658839005),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L4184S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4184S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4184S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L4187S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4187S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4187S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L4188S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4188S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4188S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L4189S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4189S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4189S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L4189S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4189S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4189S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L4192S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4192S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4192S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L4192S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4192S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4192S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L4197S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4197S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4197S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L4197S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4197S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4197S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L4197S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4197S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4197S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L4197S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4197S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4197S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L4197S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4197S11O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4197S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L4201S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4201S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4201S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L4207S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4207S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4207S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L4207S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4207S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4207S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L4208S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4208S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4208S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0009
