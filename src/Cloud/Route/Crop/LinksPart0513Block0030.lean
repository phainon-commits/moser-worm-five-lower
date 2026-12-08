import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0030
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,7373,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(-2719696793371279,-2039772595028460),(-3991633304034780,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((513,7385,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3535808493365893),(-1359848396685640,-1019886297514230),(-538180155470775,-269090077735388)]),((513,7386,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3657187348794961),(-1359848396685640,-1019886297514230),(-538180155470775,-269090077735388)]),((513,7386,1,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,5305678314021330),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3245695972857911),(-1359848396685640,-679924198342820),(-538180155470775,0)]),((513,7422,1,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3465343372156203),(-2379734694199870,-2039772595028460),(-1076360310941549,0)]),((513,7423,1,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-4305441243766195,-3499378335548138),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,7424,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3231580610761821),(-1529829446271345,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7424,1,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3231580610761821),(-1699810495857050,-1529829446271345),(-1076360310941549,-538180155470775)]),((513,7425,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3741431323136584),(-1529829446271345,-1359848396685640),(-538180155470775,0)]),((513,7425,1,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3771887906408595),(-1699810495857050,-1529829446271345),(-538180155470775,0)]),((513,7429,2,0),[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3498171010560034),(-4759469388399738,-4079545190056918),(-4305441243766195,-3487367775773896),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7429,5,0),[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3498171010560034),(-5439393586742557,-4759469388399738),(-4305441243766195,-3497486823704642),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7442,3,0),[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3767261088295421),(-4759469388399738,-4079545190056918),(-4305441243766195,-3421423548014146),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((513,7442,7,0),[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-4305441243766195,-3411083283269703),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((513,7455,0,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2457757711268215),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]),((513,7473,0,0),[(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-679924198342820,0),(-3646907612429512,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-1076360310941549,-807270233206162)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L7373S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7373S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7373S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L7385S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7385S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7385S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L7386S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7386S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7386S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L7386S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7386S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7386S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L7422S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7422S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7422S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L7423S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7423S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7423S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L7424S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7424S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7424S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L7424S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7424S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7424S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L7425S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7425S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7425S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L7425S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7425S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7425S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L7429S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7429S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7429S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L7429S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7429S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7429S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L7442S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7442S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7442S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L7442S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7442S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7442S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L7455S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7455S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7455S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L7473S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7473S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7473S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0030
