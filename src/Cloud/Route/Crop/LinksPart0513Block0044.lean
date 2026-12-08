import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0044
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0044
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,9590,18,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3846720438392924,-2152720621883098),(-2719696793371279,0),(-1946194910459112,0)]),((513,9590,20,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3846720438392924,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]),((513,9590,21,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1957878328756421,0)]),((513,9590,23,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-883419617721533),(-2719696793371279,0),(-1488693319576963,0)]),((513,9590,24,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-858829243180149),(-2719696793371279,0),(-2152720621883098,0)]),((513,9600,0,0),[(61899580330248853,62194340236583371),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5439393586742557,-5099431487571148),(-2152720621883098,-1883630544147711),(-8499052479285246,-8159090380113836),(-3229080932824647,-2308215145209422),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9611,2,0),[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-2690900777353873,-2232751388701321),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9613,0,0),[(61604820423914335,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-7479166181771017,-6799241983428197),(-3229080932824647,-2438816652099405),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9613,1,0),[(61604820423914335,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-7479166181771017,-6799241983428197),(-3229080932824647,-2426445804354973),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9613,2,0),[(61310060517579817,61604820423914335),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-7479166181771017,-6799241983428197),(-3229080932824647,-2322367256678471),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9613,3,0),[(61310060517579817,61604820423914335),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-7479166181771017,-6799241983428197),(-3229080932824647,-2294661832346828),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9613,4,0),[(61604820423914335,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-8159090380113836,-7479166181771017),(-3229080932824647,-2445198793203344),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9613,5,0),[(61604820423914335,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-8159090380113836,-7479166181771017),(-3229080932824647,-2411122036406868),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9613,6,0),[(61310060517579817,61604820423914335),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-8159090380113836,-7479166181771017),(-3229080932824647,-2341162038931384),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9613,7,0),[(61310060517579817,61604820423914335),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-8159090380113836,-7479166181771017),(-3229080932824647,-2299969594723662),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9615,0,0),[(62194340236583371,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-8159090380113836,-6799241983428197),(-3229080932824647,-2362741126617922),(-2719696793371279,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L9590S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9590S18O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9590S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L9590S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9590S20O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9590S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L9590S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9590S21O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9590S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L9590S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9590S23O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9590S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L9590S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9590S24O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9590S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L9600S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9600S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9600S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L9611S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9611S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9611S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L9613S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9613S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9613S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L9613S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9613S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9613S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L9613S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9613S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9613S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L9613S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9613S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9613S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L9613S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9613S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9613S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L9613S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9613S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9613S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L9613S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9613S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9613S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L9613S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9613S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9613S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L9615S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9615S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9615S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0044
