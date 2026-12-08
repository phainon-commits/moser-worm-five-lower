import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0005
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,448,3,0),[(60720540704910780,61015300611245298),(325414936593308252,327183496031315362),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5784253305472735),(-1359848396685640,0),(-1076360310941549,-538180155470775)]),((577,448,5,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4417606815221573),(-1359848396685640,0),(-1076360310941549,-538180155470775)]),((577,448,7,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4491161766063609),(-1359848396685640,0),(-1076360310941549,-538180155470775)]),((577,454,0,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(5439393586742556,8159090380113834),(-5885832895788003,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-339962099171410,0),(-2152720621883098,-1614540466412324)]),((577,457,1,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(5439393586742556,8159090380113834),(-6125809183516276,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((577,471,0,0),[(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(5305678314021330,6189958033024885),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4804172028229024),(-1359848396685640,0),(-1076360310941549,-807270233206162)]),((577,495,2,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-2690319272569985),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,495,3,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-2731214839490270),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,495,4,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-2690317110842164),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,495,5,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-3336841623556486),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,495,6,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-3275489626264773),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,495,14,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-2627630606908868),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,495,15,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-2627629165756987),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,500,1,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-4305441243766195,-3327905040743902),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,516,0,0),[(60720540704910780,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3498171010560034,-3229080932824647),(-3399620991714099,-2719696793371279),(-4305441243766195,-3479300207545410),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,516,1,0),[(60720540704910780,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3498171010560034,-3229080932824647),(-4079545190056918,-3399620991714099),(-4305441243766195,-3489822778002768),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L448S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L448S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L448S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L448S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L448S5O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L448S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L448S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L448S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L448S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L454S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L454S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L454S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L457S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L457S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L457S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L471S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L471S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L471S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L495S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L495S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L495S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L495S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L495S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L495S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L495S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L495S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L495S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L495S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L495S5O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L495S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L495S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L495S6O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L495S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L495S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L495S14O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L495S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L495S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L495S15O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L495S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L500S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L500S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L500S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L516S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L516S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L516S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L516S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L516S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L516S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0005
