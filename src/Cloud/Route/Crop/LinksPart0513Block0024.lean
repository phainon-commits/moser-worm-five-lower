import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0024
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0024
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,6859,1,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3467825756270810),(-2719696793371279,-2379734694199870),(-538180155470775,-269090077735388)]),((513,6860,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-1699810495857050,-1359848396685640),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3601801720289589),(-2379734694199870,-2039772595028460),(-538180155470775,-269090077735388)]),((513,6862,0,0),[(60720540704910780,61310060517579817),(330720614907329582,332489174345336692),(2652839157010665,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3445549151073984),(-2039772595028460,-1359848396685640),(-807270233206162,-538180155470775)]),((513,6865,1,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2566741939946819),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6870,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3300428759561299),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]),((513,6870,1,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3631969352609508),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]),((513,6870,2,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3289571121291664),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]),((513,6878,0,0),[(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(2210699297508887,2652839157010665),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3534203050170728),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6879,2,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3320698560764169),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]),((513,6880,1,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3366378751928573),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6882,0,0),[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3745897452815055),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6882,1,0),[(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3727130052447876),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6882,2,0),[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3702731351106634),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6882,3,0),[(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3683963950739455),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6882,5,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3305340205170925),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6884,0,0),[(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(2210699297508887,2652839157010665),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3530995046084159),(-2039772595028460,-1359848396685640),(-538180155470775,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L6859S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6859S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6859S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L6860S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6860S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6860S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L6862S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6862S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6862S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L6865S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6865S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6865S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L6870S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6870S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6870S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L6870S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6870S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6870S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L6870S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6870S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6870S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L6878S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6878S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6878S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L6879S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6879S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6879S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L6880S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6880S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6880S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L6882S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6882S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6882S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L6882S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6882S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6882S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L6882S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6882S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6882S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L6882S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6882S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6882S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L6882S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6882S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6882S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L6884S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6884S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6884S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0024
