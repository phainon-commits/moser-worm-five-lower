import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0004
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,434,3,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4513081686169946),(-679924198342820,0),(-1076360310941549,-538180155470775)]),((577,436,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4350428961451893),(-679924198342820,0),(-1076360310941549,-538180155470775)]),((577,438,0,0),[(59541501079572706,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4384856638731334),(-1359848396685640,0),(-1076360310941549,-941815272073856)]),((577,438,1,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4354095972412483),(-1359848396685640,0),(-1076360310941549,-538180155470775)]),((577,439,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4569378843239899),(-849905247928525,-679924198342820),(-1076360310941549,-538180155470775)]),((577,439,2,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4541353483190727),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,441,0,0),[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-5381801554707744,-4320646837260077),(-679924198342820,0),(-1076360310941549,-941815272073856)]),((577,441,3,0),[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4357424312681095),(-679924198342820,0),(-1076360310941549,-538180155470775)]),((577,443,0,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4694067303963129),(-679924198342820,0),(-1076360310941549,-941815272073856)]),((577,443,4,0),[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4357423592105155),(-679924198342820,0),(-1076360310941549,-538180155470775)]),((577,444,4,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4435819372114659),(-1359848396685640,0),(-1076360310941549,-538180155470775)]),((577,447,0,0),[(61015300611245298,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4822797475135947),(-1359848396685640,0),(-1076360310941549,-538180155470775)]),((577,447,2,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4491160324911728),(-1359848396685640,0),(-1076360310941549,-538180155470775)]),((577,448,0,0),[(61015300611245298,61310060517579817),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5628154218932431),(-1359848396685640,0),(-1076360310941549,-538180155470775)]),((577,448,1,0),[(60720540704910780,61015300611245298),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5662795907266165),(-1359848396685640,0),(-1076360310941549,-538180155470775)]),((577,448,2,0),[(61015300611245298,61310060517579817),(325414936593308252,327183496031315362),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5803320465431111),(-1359848396685640,0),(-1076360310941549,-538180155470775)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L434S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L434S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L434S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L436S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L436S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L436S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L438S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L438S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L438S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L438S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L438S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L438S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L439S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L439S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L439S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L439S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L439S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L439S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L441S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L441S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L441S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L441S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L441S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L441S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L443S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L443S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L443S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L443S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L443S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L443S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L444S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L444S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L444S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L447S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L447S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L447S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L447S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L447S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L447S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L448S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L448S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L448S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L448S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L448S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L448S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L448S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L448S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L448S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0004
