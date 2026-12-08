import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0007
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,4012,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3094979016512442,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2602834147648536),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4012,2,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2572982127590504),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4016,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2421872308861386),(-3399620991714099,-3059658892542689),(-538180155470775,0)]),((513,4016,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2517100742838150),(-3399620991714099,-3059658892542689),(-538180155470775,0)]),((513,4016,5,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2183026604783568),(-3399620991714099,-3059658892542689),(-538180155470775,0)]),((513,4017,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2358888207064714),(-3059658892542689,-2719696793371279),(-538180155470775,0)]),((513,4017,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2454594382889950),(-3059658892542689,-2719696793371279),(-538180155470775,0)]),((513,4021,0,0),[(60720540704910780,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3971786480908914,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3739583090885509,-3399620991714099),(-1076360310941549,0)]),((513,4040,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-7139204082599607),(-2690900777353873,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2253332478710434),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]),((513,4040,7,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-7139204082599607),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4244084202442899,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]),((513,4042,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-7139204082599607,-6799241983428197),(-2689184365463888,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2360403578267332),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]),((513,4042,5,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-7139204082599607,-6799241983428197),(-2418064785592423,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2683669077216224),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]),((513,4042,6,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,5305678314021330),(-7139204082599607,-6799241983428197),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2240647459855997),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]),((513,4042,7,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,5305678314021330),(-7139204082599607,-6799241983428197),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4154062650211316,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]),((513,4061,1,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2421810699618486,-2152720621883098),(-10878787173485114,-10198862975142295),(-3229080932824647,-2215072058004116),(-3059658892542689,-2719696793371279),(-538180155470775,0)]),((513,4066,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2215154203661319),(-2889677842956984,-2719696793371279),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L4012S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4012S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4012S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L4012S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4012S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4012S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L4016S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4016S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4016S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L4016S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4016S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4016S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L4016S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4016S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4016S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L4017S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4017S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4017S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L4017S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4017S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4017S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L4021S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4021S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4021S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L4040S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4040S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4040S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L4040S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4040S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4040S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L4042S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4042S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4042S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L4042S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4042S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4042S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L4042S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4042S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4042S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L4042S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4042S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4042S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L4061S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4061S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4061S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L4066S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4066S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4066S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0007
