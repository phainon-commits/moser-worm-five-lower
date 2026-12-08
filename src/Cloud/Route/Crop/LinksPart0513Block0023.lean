import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0023
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,6797,1,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3631969352609508),(-2209753644614165,-2039772595028460),(-1076360310941549,-538180155470775)]),((513,6801,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3780694785551910),(-2209753644614165,-2039772595028460),(-538180155470775,0)]),((513,6801,1,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3349940973576641),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6809,1,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2610776335663397),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]),((513,6810,0,0),[(60720540704910780,61310060517579817),(330720614907329582,332489174345336692),(2652839157010665,3537118876014220),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3413590166966283),(-2039772595028460,-1359848396685640),(-807270233206162,-538180155470775)]),((513,6817,0,0),[(59541501079572706,60131020892241743),(325414936593308252,327183496031315362),(3094979016512442,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3434647557671986),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6818,0,0),[(60720540704910780,61310060517579817),(330720614907329582,332489174345336692),(2652839157010665,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3368843842220610),(-2719696793371279,-2039772595028460),(-807270233206162,-538180155470775)]),((513,6820,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3365356254669174),(-2379734694199870,-2039772595028460),(-538180155470775,-269090077735388)]),((513,6820,1,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3416210181085502),(-2719696793371279,-2379734694199870),(-538180155470775,-269090077735388)]),((513,6823,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-5779355685913967,-5439393586742557),(-3767261088295421,-3309040362624772),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6825,0,0),[(60720540704910780,61310060517579817),(330720614907329582,332489174345336692),(3094979016512442,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3300515228674145),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6829,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-5779355685913967,-5439393586742557),(-3767261088295421,-3249560421626165),(-2039772595028460,-1699810495857050),(-538180155470775,0)]),((513,6834,1,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2485765777494817),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6846,0,0),[(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(3316048946263331,3537118876014220),(-2379734694199870,-2039772595028460),(-3056998030774849,-2690900777353873),(-5439393586742557,-4759469388399738),(-3767261088295421,-3391856155452563),(-2039772595028460,-1699810495857050),(-807270233206162,-538180155470775)]),((513,6854,2,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2485766498070757),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6859,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3417249251591529),(-2379734694199870,-2039772595028460),(-538180155470775,-269090077735388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L6797S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6797S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6797S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L6801S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6801S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6801S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L6801S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6801S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6801S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L6809S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6809S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6809S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L6810S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6810S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6810S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L6817S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6817S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6817S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L6818S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6818S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6818S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L6820S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6820S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6820S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L6820S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6820S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6820S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L6823S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6823S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6823S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L6825S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6825S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6825S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L6829S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6829S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6829S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L6834S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6834S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6834S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L6846S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6846S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6846S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L6854S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6854S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6854S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L6859S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6859S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6859S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0023
