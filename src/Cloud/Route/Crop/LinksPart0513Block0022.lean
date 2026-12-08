import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0022
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,6713,9,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-2949000270558624,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6713,10,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-2949000270558624,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6713,11,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-3162635184210392,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6713,12,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-3097654366482929,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6713,13,0),[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-3021116231247723,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6724,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2408901941934559),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6724,5,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2512688656355208),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6724,6,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,2652839157010665),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2176361997911000),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6725,7,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2437635628133123),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6725,8,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2485942318600210),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6734,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2425405292697066),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6735,0,0),[(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(1768559438007110,3537118876014220),(-3399620991714099,-2719696793371279),(-2421810699618486,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2622653588888669),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,6736,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2296201703131419),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,6755,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3094979016512442,3537118876014220),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3692209501225216),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6763,0,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-2719696793371279,-2039772595028460),(-3767261088295421,-3229080932824647),(-6119317785085377,-5439393586742557),(-4305441243766195,-3578779318994471),(-2039772595028460,-1359848396685640),(-807270233206162,-538180155470775)]),((513,6797,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3300428759561299),(-2209753644614165,-2039772595028460),(-1076360310941549,-538180155470775)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L6713S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6713S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6713S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L6713S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6713S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6713S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L6713S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6713S11O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6713S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L6713S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6713S12O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6713S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L6713S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6713S13O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6713S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L6724S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6724S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6724S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L6724S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6724S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6724S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L6724S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6724S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6724S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L6725S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6725S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6725S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L6725S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6725S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6725S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L6734S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6734S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6734S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L6735S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6735S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6735S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L6736S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6736S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6736S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L6755S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6755S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6755S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L6763S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6763S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6763S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L6797S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6797S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6797S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0022
