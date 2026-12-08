import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0000
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,192,0,0),[(62489100142917890,63668139768255964),(311266461089251372,318340698841279812),(0,3537118876014220),(0,1359848396685639),(-7605643021906275,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6902367389279561),(-3059658892542689,-2719696793371279),(-2152720621883098,0)]),((577,192,4,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-327934831042550),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]),((577,192,5,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,-100384875406118),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]),((577,192,8,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-6886189738842107,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,-2300945975122876),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]),((577,215,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-5321463407764144,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-4305441243766195,0)]),((577,215,1,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-6315526740554975,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]),((577,215,5,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8572770505469788,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]),((577,215,7,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8572770505469788,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]),((577,287,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,-270442238487508),(-2719696793371279,0),(-4305441243766195,0)]),((577,287,12,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-69277612059944),(-2719696793371279,0),(-4305441243766195,0)]),((577,287,23,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8529096397723400,-4305441243766195),(-5439393586742557,0),(-4305441243766195,-640713788331103),(-2719696793371279,0),(-4305441243766195,0)]),((577,287,24,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-8529454523965769,-4305441243766195),(-5439393586742557,0),(-4305441243766195,-640715950058924),(-2719696793371279,0),(-4305441243766195,0)]),((577,314,0,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4375153363118187),(-1699810495857050,-1359848396685640),(-538180155470775,0)]),((577,335,3,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-4305441243766195,-3425433553122356),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]),((577,335,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(0,679924198342819),(-3767261088295421,-3229080932824647),(-3399620991714099,-2719696793371279),(-4305441243766195,-3465024877590556),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]),((577,337,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3404193856703737),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L192S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L192S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L192S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L192S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L192S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L192S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L192S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L192S5O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L192S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L192S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L192S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L192S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L215S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L215S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L215S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L215S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L215S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L215S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L215S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L215S5O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L215S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L215S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L215S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L215S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L287S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L287S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L287S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L287S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L287S12O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L287S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L287S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L287S23O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L287S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L287S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L287S24O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L287S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L314S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L314S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L314S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L335S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L335S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L335S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L335S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L335S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L335S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L337S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L337S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L337S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0000
