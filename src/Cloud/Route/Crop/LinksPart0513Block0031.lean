import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0031
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,7474,3,0),[(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-679924198342820,-339962099171410),(-3767261088295421,-3498171010560034),(-4759469388399738,-4079545190056918),(-4305441243766195,-3916320147898218),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]),((513,7474,4,0),[(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-679924198342820,-339962099171410),(-3767261088295421,-3498171010560034),(-4759469388399738,-4079545190056918),(-4305441243766195,-3929559289650806),(-1869791545442755,-1784801020649903),(-807270233206162,-538180155470775)]),((513,7474,5,0),[(60720540704910780,61015300611245298),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-679924198342820,-339962099171410),(-3767261088295421,-3498171010560034),(-4759469388399738,-4079545190056918),(-4305441243766195,-3897657231042394),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]),((513,7477,0,0),[(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-339962099171410,0),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3787038736131009),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]),((513,7477,1,0),[(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-339962099171410,0),(-3640264622835155,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3816747361576907),(-1869791545442755,-1784801020649903),(-807270233206162,-538180155470775)]),((513,7477,2,0),[(60720540704910780,61015300611245298),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-339962099171410,0),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3768377260427067),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]),((513,7477,3,0),[(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-339962099171410,0),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3949501228800803),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]),((513,7477,4,0),[(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-339962099171410,0),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3930840473672800),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]),((513,7481,3,0),[(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-679924198342820,0),(-3498171010560034,-3363625971692341),(-4759469388399738,-4079545190056918),(-4305441243766195,-3791575482251637),(-1529829446271345,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7482,4,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,5305678314021330),(-679924198342820,0),(-3632474476343715,-3229080932824647),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,7492,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3283334536527682),(-2209753644614165,-2039772595028460),(-538180155470775,0)]),((513,7492,1,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3269462729099440),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7495,0,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3502635338798652),(-2039772595028460,-1359848396685640),(-538180155470775,-403635116603082)]),((513,7509,0,0),[(59836260985907224,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3293370718225284),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((513,7509,1,0),[(59541501079572706,59836260985907224),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3268198118324075),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((513,7524,0,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3498171010560034,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3323833066104818),(-1359848396685640,-679924198342820),(-538180155470775,-403635116603082)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L7474S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7474S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7474S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L7474S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7474S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7474S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L7474S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7474S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7474S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L7477S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7477S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7477S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L7477S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7477S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7477S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L7477S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7477S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7477S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L7477S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7477S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7477S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L7477S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7477S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7477S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L7481S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7481S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7481S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L7482S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7482S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7482S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L7492S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7492S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7492S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L7492S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7492S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7492S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L7495S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7495S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7495S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L7509S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7509S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7509S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L7509S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7509S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7509S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L7524S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7524S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7524S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0031
