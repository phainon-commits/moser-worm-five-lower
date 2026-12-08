import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0037
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0037
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,7972,7,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-2152720621883098,-578985650398512),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,7992,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1246765712202142),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,8000,3,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-148633199222033),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,8000,4,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-256486844250183),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,8000,6,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2006562601016266,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-539562220124421),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,8005,4,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1086067910010338),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8005,6,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2024869553357542,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1401609555454305),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8008,1,0),[(60131020892241743,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-2152720621883098,-1614540466412324),(-9518938776799475,-8839014578456656),(-4265632305364001,-3229080932824647),(-2719696793371279,-2379734694199870),(-538180155470775,0)]),((513,8009,2,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1306578559285205),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,8012,2,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1170531660013776),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,8016,8,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1202596568784713),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8018,0,0),[(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1883630544147711,-1614540466412324),(-10198862975142295,-9518938776799475),(-3229080932824647,-2176247426336480),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,8022,8,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,4421398595017775),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1140944091325862),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,8022,10,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,4421398595017775),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1430202729344495),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,8048,2,0),[(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-2132458747015573,-1614540466412324),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,8052,1,0),[(60131020892241743,61310060517579817),(332489174345336692,332931314204838469),(4421398595017775,5305678314021330),(-4759469388399738,-4079545190056918),(-2143647129641842,-1614540466412324),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L7972S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7972S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7972S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L7992S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7992S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7992S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L8000S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8000S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8000S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L8000S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8000S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8000S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L8000S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8000S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8000S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L8005S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8005S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8005S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L8005S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8005S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8005S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L8008S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8008S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8008S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L8009S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8009S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8009S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L8012S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8012S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8012S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L8016S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8016S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8016S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L8018S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8018S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8018S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L8022S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8022S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8022S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L8022S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8022S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8022S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L8048S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8048S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8048S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L8052S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8052S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8052S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0037
