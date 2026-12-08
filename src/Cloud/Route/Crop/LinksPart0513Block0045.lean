import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0045
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0045
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,9615,1,0),[(62194340236583371,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2335891746503450),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9615,2,0),[(61899580330248853,62194340236583371),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2246151939464555),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9615,3,0),[(61899580330248853,62194340236583371),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2219829300362500),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9615,4,0),[(62194340236583371,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2671271568161999),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9615,5,0),[(62194340236583371,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2644208897569174),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9615,6,0),[(61899580330248853,62194340236583371),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2554683101584572),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9615,7,0),[(61899580330248853,62194340236583371),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2528359741906576),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9615,9,0),[(61899580330248853,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-1883630544147711,-1614540466412324),(-6799241983428197,-5747730193358671),(-3744439007111728,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9615,11,0),[(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(-5099431487571148,-4759469388399738),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9615,13,0),[(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9630,2,0),[(61604820423914335,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2362007580310616),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9630,3,0),[(61310060517579817,61604820423914335),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2247367551075975),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9630,5,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-4106385743116121,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9633,0,0),[(61310060517579817,61604820423914335),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4249526239642623,-4079545190056918),(-2152720621883098,-2018175583015405),(-8159090380113836,-7479166181771017),(-3229080932824647,-2313251971032673),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]),((513,9633,1,0),[(61310060517579817,61604820423914335),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4419507289228328,-4249526239642623),(-2152720621883098,-2018175583015405),(-8159090380113836,-7479166181771017),(-3229080932824647,-2272589150141130),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]),((513,9633,3,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-4232935451493351,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L9615S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L9615S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L9615S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L9615S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L9615S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L9615S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L9615S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L9615S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L9615S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S11O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L9615S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S13O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L9630S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9630S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9630S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L9630S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9630S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9630S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L9630S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9630S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9630S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L9633S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L9633S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L9633S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0045
