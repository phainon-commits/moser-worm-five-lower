import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0046
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0046
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,9633,5,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-4232935451493351,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9633,7,0),[(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-4137183158807931,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9633,9,0),[(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-4137183158807931,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9633,11,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2245777960551498),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9633,12,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2185632927959920),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9633,13,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2245777960551498),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9633,14,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2185632927959920),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9633,19,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2185787131211161),(-1359848396685640,-679924198342820),(-1076360310941549,0)]),((513,9634,0,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-2018175583015405),(-6799241983428197,-6629260933842492),(-3229080932824647,-2368825669858485),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9634,1,0),[(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-4174302187224689,-3229080932824647),(-1359848396685640,0),(-1076360310941549,-47672583639552)]),((513,9636,0,0),[(61899580330248853,62194340236583371),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4249526239642623,-4079545190056918),(-2152720621883098,-2018175583015405),(-8159090380113836,-6799241983428197),(-3229080932824647,-2457444981310090),(-2719696793371279,-1359848396685640),(-1044549765477565,0)]),((513,9636,1,0),[(61899580330248853,62194340236583371),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4419507289228328,-4249526239642623),(-2152720621883098,-2018175583015405),(-8159090380113836,-6799241983428197),(-3229080932824647,-2418355898272335),(-2719696793371279,-1359848396685640),(-1044590117730227,0)]),((513,9636,4,0),[(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-4229976766682154,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9636,5,0),[(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2388585303295565),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9636,7,0),[(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2388585303295565),(-1359848396685640,0),(-1076360310941549,0)]),((513,9636,9,0),[(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-4104180780738560,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L9633S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L9633S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L9633S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L9633S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S11O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L9633S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S12O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L9633S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S13O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L9633S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S14O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L9633S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9633S19O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9633S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L9634S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9634S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9634S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L9634S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9634S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9634S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L9636S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9636S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9636S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L9636S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9636S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9636S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L9636S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9636S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9636S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L9636S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9636S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9636S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L9636S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9636S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9636S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L9636S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9636S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9636S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0046
