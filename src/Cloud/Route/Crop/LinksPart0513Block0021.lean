import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0021
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0021
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,6660,5,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3132300378272305,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6662,3,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2218272856331280),(-2719696793371279,-1359848396685640),(-538180155470775,0)]),((513,6676,3,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2464425921020484),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6676,7,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-4759469388399738,-4079545190056918),(-2642693526366558,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2568211914865193),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6680,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2252311422602917),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,6680,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2350030887605572),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,6683,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3094979016512442,3537118876014220),(-4079545190056918,-3399620991714099),(-4239556823809496,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3707690354728324),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6696,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3094979016512442,3537118876014220),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3692209501225216),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,6712,2,0),[(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-3051347994826335,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6712,3,0),[(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-3399620991714099,-2719696793371279),(-3115397107862888,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6712,6,0),[(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-2992179342633972,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6712,7,0),[(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-2992179342633972,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6712,8,0),[(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-3205814256285740,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6712,9,0),[(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-3140833438558277,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6713,3,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-3008168922750988,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6713,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-3399620991714099,-2719696793371279),(-3072218035787540,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L6660S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6660S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6660S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L6662S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6662S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6662S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L6676S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6676S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6676S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L6676S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6676S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6676S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L6680S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6680S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6680S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L6680S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6680S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6680S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L6683S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6683S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6683S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L6696S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6696S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6696S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L6712S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6712S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6712S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L6712S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6712S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6712S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L6712S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6712S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6712S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L6712S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6712S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6712S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L6712S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6712S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6712S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L6712S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6712S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6712S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L6713S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6713S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6713S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L6713S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6713S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6713S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0021
