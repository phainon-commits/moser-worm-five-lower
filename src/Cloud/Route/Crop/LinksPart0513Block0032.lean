import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0032
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0032
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,7524,3,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3365885157409413),(-1359848396685640,-679924198342820),(-538180155470775,0)]),((513,7525,0,0),[(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2202474228838465),(-679924198342820,-339962099171410),(-1076360310941549,0)]),((513,7525,6,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2589878912816457),(-679924198342820,0),(-1076360310941549,0)]),((513,7542,12,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2220048355448375),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7546,2,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-3229080932824647,-2690900777353873),(-8159090380113836,-7479166181771017),(-3229080932824647,-2636857581825425),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7546,3,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-3229080932824647,-2690900777353873),(-7479166181771017,-6799241983428197),(-3229080932824647,-2681577245261303),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7560,1,0),[(59541501079572706,60131020892241743),(325414936593308252,327183496031315362),(3537118876014220,3979258735515997),(-5439393586742557,-4079545190056918),(-3081894650090894,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,7567,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2287817081489165),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]),((513,7567,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-5439393586742557,-4759469388399738),(-2584732559450270,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2456994621347353),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]),((513,7570,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2173879613796394),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7579,3,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-2690900777353873,-2421810699618486),(-6119317785085377,-5439393586742557),(-4305172468940433,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7580,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-2421810699618486,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2359484123367408),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7580,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-2421810699618486,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2496941910330099),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7580,4,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-2421810699618486,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2239403745782903),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7592,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2421810699618486,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2322754926534395),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7592,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2421810699618486,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2387998033904156),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L7524S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7524S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7524S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L7525S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7525S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7525S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L7525S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7525S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7525S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L7542S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7542S12O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7542S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L7546S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7546S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7546S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L7546S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7546S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7546S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L7560S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7560S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7560S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L7567S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7567S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7567S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L7567S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7567S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7567S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L7570S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7570S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7570S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L7579S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7579S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7579S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L7580S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7580S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7580S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L7580S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7580S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7580S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L7580S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7580S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7580S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L7592S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7592S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7592S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L7592S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7592S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7592S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0032
