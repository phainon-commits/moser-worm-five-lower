import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0034
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0034
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,7622,3,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2597952966228407),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7623,8,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2275681862077238),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7647,1,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2172137981748497),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,7672,1,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2468906462217764,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2565849866932630),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((513,7715,3,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2275681862077238),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7726,3,0),[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3219655078948545,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,7726,5,0),[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3089752530720730,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,7763,2,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-3229080932824647,-2274706202253964),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7763,3,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-4759469388399738,-4079545190056918),(-3229080932824647,-2261552809038281),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7773,7,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-3229080932824647,-2274706202253964),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,7773,8,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-4759469388399738,-4079545190056918),(-3229080932824647,-2592184755825671),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,7773,14,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-4759469388399738,-4079545190056918),(-3229080932824647,-2269691714284865),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,7773,19,0),[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-4759469388399738,-4079545190056918),(-3229080932824647,-2162137828847913),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,7789,2,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2171209159361348),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((513,7816,3,0),[(60720540704910780,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3275113485623895),(-1359848396685640,-1019886297514230),(-1076360310941549,0)]),((513,7816,4,0),[(60131020892241743,60720540704910780),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3494153439404448),(-1359848396685640,-1019886297514230),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L7622S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7622S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7622S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L7623S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7623S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7623S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L7647S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7647S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7647S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L7672S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7672S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7672S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L7715S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7715S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7715S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L7726S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7726S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7726S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L7726S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7726S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7726S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L7763S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7763S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7763S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L7763S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7763S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7763S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L7773S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7773S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7773S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L7773S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7773S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7773S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L7773S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7773S14O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7773S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L7773S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7773S19O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7773S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L7789S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7789S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7789S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L7816S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7816S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7816S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L7816S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7816S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7816S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0034
