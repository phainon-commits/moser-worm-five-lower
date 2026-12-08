import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0033
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0033
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,7592,4,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2421810699618486,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2168025654856752),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7592,6,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2421810699618486,-2152720621883098),(-6119317785085377,-5439393586742557),(-4185459585085522,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7592,8,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2421810699618486,-2152720621883098),(-6119317785085377,-5439393586742557),(-4245243609130969,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7592,9,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2421810699618486,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2526290968381748),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7592,10,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2421810699618486,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2305203137778637),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7595,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2208560213230908),(-2039772595028460,-1699810495857050),(-538180155470775,0)]),((513,7595,3,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2298469355615792),(-2039772595028460,-1699810495857050),(-538180155470775,0)]),((513,7596,0,0),[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2713633507120956),(-2039772595028460,-1699810495857050),(-538180155470775,0)]),((513,7596,1,0),[(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2661910566120532),(-2039772595028460,-1699810495857050),(-538180155470775,0)]),((513,7596,5,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2320374864203322),(-2039772595028460,-1699810495857050),(-538180155470775,0)]),((513,7596,9,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2295683609030286),(-2039772595028460,-1699810495857050),(-538180155470775,0)]),((513,7612,0,0),[(60131020892241743,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-2421810699618486,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2273755762588604),(-2379734694199870,-2039772595028460),(-538180155470775,0)]),((513,7612,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2273502119857591),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7612,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2362940726153407),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7613,9,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2288046224638206),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7622,1,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2172137981748497),(-2719696793371279,-2039772595028460),(-538180155470775,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L7592S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7592S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7592S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L7592S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7592S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7592S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L7592S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7592S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7592S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L7592S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7592S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7592S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L7592S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7592S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7592S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L7595S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7595S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7595S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L7595S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7595S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7595S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L7596S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7596S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7596S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L7596S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7596S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7596S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L7596S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7596S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7596S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L7596S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7596S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7596S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L7612S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7612S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7612S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L7612S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7612S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7612S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L7612S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7612S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7612S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L7613S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7613S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7613S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L7622S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7622S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7622S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0033
