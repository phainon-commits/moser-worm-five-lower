import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0042
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0042
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,9527,0,0),[(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-7479166181771017,-6799241983428197),(-2152720621883098,-1883630544147711),(-8839014578456656,-8159090380113836),(-3229080932824647,-2234751707511814),(-1699810495857050,-1359848396685640),(-269090077735388,0)]),((513,9546,5,0),[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1165141031403798),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,9546,6,0),[(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1185145660660608),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,9577,0,0),[(61310060517579817,61899580330248853),(336026293221350912,337794852659358022),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1345450388676937),(-9518938776799475,-8159090380113836),(-4116051548780368,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,9577,4,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-918928879487483),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,9577,5,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1139583643950426),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,9577,6,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1139583643950426),(-1359848396685640,0),(-1784522889595915,0)]),((513,9577,9,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3863684957757274,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,9577,10,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3863684957757274,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]),((513,9578,0,0),[(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-1614540466412324,-1345450388676937),(-9518938776799475,-8159090380113836),(-3881807442657813,-2152720621883098),(-2719696793371279,-1359848396685640),(-2021195336637548,0)]),((513,9578,4,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-1073661754044828),(-2719696793371279,-1359848396685640),(-1388894272410373,0)]),((513,9578,5,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-1022970677791026),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,9578,6,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-1022970677791026),(-1359848396685640,0),(-2002070530603942,0)]),((513,9578,7,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4262726943172392,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]),((513,9578,8,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1785226171713725,0)]),((513,9578,10,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3802385562509208,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L9527S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9527S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9527S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L9546S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9546S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9546S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L9546S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9546S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9546S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L9577S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9577S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9577S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L9577S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9577S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9577S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L9577S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9577S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9577S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L9577S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9577S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9577S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L9577S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9577S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9577S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L9577S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9577S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9577S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L9578S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9578S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9578S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L9578S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9578S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9578S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L9578S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9578S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9578S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L9578S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9578S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9578S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L9578S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9578S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9578S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L9578S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9578S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9578S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L9578S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9578S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9578S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0042
