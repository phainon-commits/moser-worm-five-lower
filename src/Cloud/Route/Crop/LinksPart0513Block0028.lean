import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0028
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0028
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,6944,3,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2447926893713620),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,6953,0,0),[(59836260985907224,60131020892241743),(336026293221350912,337794852659358022),(4421398595017775,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3767261088295421),(-9518938776799475,-8839014578456656),(-4305441243766195,-3464498857154079),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6993,1,0),[(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-3229080932824647,-2447689824229235),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6993,7,0),[(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2326380144090443),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6995,0,0),[(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-6799241983428197,-6459279884256787),(-2690900777353873,-2421810699618486),(-8839014578456656,-8159090380113836),(-4198380232272462,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6995,6,0),[(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-6799241983428197,-6459279884256787),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4188413946441077,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6995,7,0),[(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-6799241983428197,-6459279884256787),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4257050966490024,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6995,8,0),[(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-6799241983428197,-6459279884256787),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2384157364141935),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6996,7,0),[(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-6459279884256787,-6119317785085377),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2310090083806289),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7000,4,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,5305678314021330),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-8839014578456656,-8159090380113836),(-3229080932824647,-2258046486512395),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7003,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2255068346150808),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7013,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2238617597431949),(-2719696793371279,-2039772595028460),(-672725194338469,-538180155470775)]),((513,7016,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2248713586932603),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7017,0,0),[(59541501079572706,60131020892241743),(328952055469322472,330720614907329582),(3537118876014220,3979258735515997),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-3274640787807006),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7017,4,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2252343127944293),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7034,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,3979258735515997),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3453556190923479),(-2719696793371279,-2039772595028460),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L6944S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6944S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6944S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L6953S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6953S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6953S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L6993S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6993S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6993S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L6993S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6993S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6993S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L6995S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6995S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6995S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L6995S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6995S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6995S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L6995S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6995S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6995S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L6995S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6995S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6995S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L6996S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6996S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6996S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L7000S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7000S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7000S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L7003S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7003S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7003S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L7013S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7013S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7013S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L7016S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7016S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7016S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L7017S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7017S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7017S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L7017S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7017S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7017S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L7034S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7034S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7034S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0028
