import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0002
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,354,8,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-3066174565375578),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((577,354,10,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-2385597795446753),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((577,356,7,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-3531397848034832,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]),((577,356,8,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4100139070288973,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]),((577,356,9,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4100139070288973,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]),((577,387,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-6458161865649292,-5078245248880104),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]),((577,394,0,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,5747818173523107),(0,1359848396685639),(-7120713428429530,-6458161865649292),(-5439393586742557,-2719696793371279),(-6458161865649292,-5285464874934675),(-1359848396685640,-679924198342820),(-1614540466412324,-1345450388676937)]),((577,394,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(0,2719696793371278),(-7303196403026821,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]),((577,396,0,0),[(58951981266903670,61310060517579817),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-6458161865649292,-4601964007839790),(-679924198342820,0),(-1614540466412324,-1076360310941549)]),((577,396,2,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-6458161865649292,-4468773471596025),(-679924198342820,0),(-1614540466412324,-1076360310941549)]),((577,396,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-6458161865649292,-4414888082198522),(-679924198342820,0),(-1614540466412324,-1076360310941549)]),((577,397,0,0),[(58951981266903670,61310060517579817),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-6458161865649292,-4526783437676258),(-679924198342820,0),(-1614540466412324,-1076360310941549)]),((577,397,1,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(2719696793371278,5439393586742556),(-7307233069444825,-6458161865649292),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1614540466412324,-1076360310941549)]),((577,398,3,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5709689548314169,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1614540466412324)]),((577,398,4,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6290680561554757,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1614540466412324)]),((577,404,0,0),[(60720540704910780,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5017710384704781),(-1359848396685640,0),(-1614540466412324,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L354S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L354S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L354S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L354S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L354S10O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L354S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L356S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L356S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L356S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L356S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L356S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L356S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L356S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L356S9O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L356S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L387S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L387S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L387S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L394S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L394S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L394S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L394S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L394S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L394S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L396S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L396S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L396S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L396S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L396S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L396S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L396S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L396S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L396S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L397S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L397S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L397S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L397S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L397S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L397S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L398S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L398S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L398S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L398S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L398S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L398S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L404S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L404S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L404S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0002
