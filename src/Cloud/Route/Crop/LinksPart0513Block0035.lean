import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0035
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0035
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,7816,5,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2237615276298881),(-1359848396685640,-679924198342820),(-1076360310941549,0)]),((513,7821,0,0),[(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(4421398595017775,4863538454519552),(-1699810495857050,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-3767261088295421,-3394888339009679),(-1359848396685640,-1019886297514230),(-538180155470775,-269090077735388)]),((513,7821,1,0),[(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(4421398595017775,4863538454519552),(-1699810495857050,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-3767261088295421,-3376373140221633),(-1359848396685640,-1019886297514230),(-538180155470775,-269090077735388)]),((513,7821,2,0),[(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(4421398595017775,4863538454519552),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-3767261088295421,-3394887618433738),(-1359848396685640,-1019886297514230),(-538180155470775,-269090077735388)]),((513,7821,3,0),[(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(4421398595017775,4863538454519552),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-3767261088295421,-3376371699069752),(-1359848396685640,-1019886297514230),(-538180155470775,-269090077735388)]),((513,7832,0,0),[(60131020892241743,61310060517579817),(325414936593308252,327183496031315362),(3537118876014220,5305678314021330),(-1359848396685640,-1019886297514230),(-3229080932824647,-2152720621883098),(-5779355685913967,-5439393586742557),(-4305441243766195,-3238511110156389),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,7846,1,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2550420174321288),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,7860,1,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-679924198342820,0),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2550420174321288),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,7879,0,0),[(59836260985907224,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-679924198342820,0),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3313578549897281),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((513,7879,1,0),[(59541501079572706,59836260985907224),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-679924198342820,0),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3288038456266478),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((513,7889,1,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-679924198342820,0),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2165361685605170),(-1359848396685640,-679924198342820),(-1076360310941549,0)]),((513,7889,2,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-679924198342820,0),(-2690900777353873,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-2453425608714654),(-1359848396685640,-679924198342820),(-1076360310941549,0)]),((513,7893,1,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-7799903089673125,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((513,7893,3,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-1506530456405111),(-2719696793371279,0),(-2152720621883098,0)]),((513,7893,4,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-748829002425610),(-2719696793371279,0),(-2152720621883098,0)]),((513,7893,5,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-280229821485680),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L7816S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7816S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7816S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L7821S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7821S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7821S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L7821S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7821S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7821S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L7821S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7821S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7821S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L7821S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7821S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7821S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L7832S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7832S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7832S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L7846S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7846S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7846S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L7860S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7860S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7860S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L7879S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7879S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7879S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L7879S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7879S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7879S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L7889S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7889S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7889S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L7889S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7889S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7889S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L7893S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7893S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7893S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L7893S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7893S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7893S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L7893S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7893S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7893S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L7893S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7893S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7893S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0035
