import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0029
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0029
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,7038,1,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-9518938776799475,-8839014578456656),(-4305441243766195,-3263036632863138),(-2719696793371279,-2039772595028460),(-672725194338469,-538180155470775)]),((513,7080,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,3979258735515997),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3415228036078765),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7091,0,0),[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(-4079545190056918,-3399620991714099),(-3739459106787767,-3229080932824647),(-7479166181771017,-6799241983428197),(-4305441243766195,-3374126384439531),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]),((513,7091,1,0),[(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(-4079545190056918,-3399620991714099),(-3759532911334853,-3229080932824647),(-7479166181771017,-6799241983428197),(-4305441243766195,-3349066914960960),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]),((513,7100,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,3979258735515997),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3556818326059532),(-2719696793371279,-1359848396685640),(-538180155470775,0)]),((513,7149,0,0),[(59836260985907224,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3251968586418912),(-5439393586742557,-4759469388399738),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-538180155470775,-269090077735388)]),((513,7203,0,0),[(61015300611245298,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3767261088295421),(-6119317785085377,-5439393586742557),(-4305441243766195,-3394768723403576),(-1359848396685640,-1189867347099935),(-538180155470775,-403635116603082)]),((513,7247,0,0),[(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-2039772595028460,-1359848396685640),(-3968969749557971,-3229080932824647),(-6119317785085377,-5439393586742557),(-4305441243766195,-3373006609428181),(-2209753644614165,-2039772595028460),(-807270233206162,-538180155470775)]),((513,7247,1,0),[(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-2039772595028460,-1359848396685640),(-4008748423770669,-3229080932824647),(-6799241983428197,-6119317785085377),(-4305441243766195,-3452822644616173),(-2209753644614165,-2039772595028460),(-807270233206162,-538180155470775)]),((513,7247,2,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3950302509246505,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3449746505926694),(-2209753644614165,-2039772595028460),(-1076360310941549,-538180155470775)]),((513,7248,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-1359848396685640),(-3886947310840538,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3447268445267729),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7271,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3556818326059532),(-2719696793371279,-1359848396685640),(-538180155470775,0)]),((513,7291,1,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229307914245865),(-2379734694199870,-2209753644614165),(-538180155470775,0)]),((513,7293,0,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-2039772595028460,-1699810495857050),(-3498171010560034,-3229080932824647),(-5779355685913967,-5439393586742557),(-4305441243766195,-3260552807596651),(-2039772595028460,-1359848396685640),(-538180155470775,-269090077735388)]),((513,7308,2,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3465343372156203),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]),((513,7308,3,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3493995633273505),(-2379734694199870,-2209753644614165),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L7038S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7038S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7038S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L7080S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7080S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7080S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L7091S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7091S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7091S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L7091S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7091S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7091S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L7100S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7100S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7100S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L7149S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7149S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7149S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L7203S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7203S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7203S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L7247S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7247S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7247S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L7247S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7247S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7247S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L7247S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7247S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7247S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L7248S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7248S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7248S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L7271S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7271S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7271S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L7291S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7291S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7291S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L7293S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7293S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7293S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L7308S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7308S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7308S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L7308S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7308S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7308S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0029
