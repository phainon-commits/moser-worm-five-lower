import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0020
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0020
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,6591,3,0),[(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-8159090380113836,-7479166181771017),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2355038169815268),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6610,1,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3767261088295421),(-8159090380113836,-6799241983428197),(-4305441243766195,-3544235628988629),(-2719696793371279,-1359848396685640),(-538180155470775,0)]),((513,6611,1,0),[(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3312828430343346),(-2719696793371279,-1359848396685640),(-538180155470775,0)]),((513,6616,2,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3137478436979871,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6616,5,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-2812268103567894,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2239499582382973),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6619,0,0),[(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-3229080932824647,-2306728597044420),(-2039772595028460,-1359848396685640),(-269090077735388,0)]),((513,6621,1,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3109832099875339,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6621,5,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-2787770683322820,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2273290270531119),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6630,2,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-3229080932824647,-2398287858332772),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6630,5,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2495017251993346),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,6631,5,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2314324908607898),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,6640,4,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3045984748102092,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6649,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2318713936660748),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,6653,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3094979016512442,3537118876014220),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3499421570104561),(-2719696793371279,-1359848396685640),(-538180155470775,0)]),((513,6660,1,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3128681645899720,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,6660,3,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-2875865415489829,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L6591S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6591S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6591S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L6610S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6610S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6610S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L6611S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6611S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6611S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L6616S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6616S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6616S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L6616S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6616S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6616S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L6619S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6619S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6619S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L6621S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6621S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6621S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L6621S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6621S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6621S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L6630S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6630S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6630S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L6630S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6630S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6630S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L6631S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6631S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6631S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L6640S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6640S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6640S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L6649S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6649S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6649S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L6653S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6653S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6653S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L6660S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6660S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6660S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L6660S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6660S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6660S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0020
