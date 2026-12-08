import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0003
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,407,0,0),[(60720540704910780,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4405208585591407),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]),((577,407,1,0),[(60720540704910780,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4404225720008729),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]),((577,408,0,0),[(60720540704910780,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4349157865493064),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]),((577,415,0,0),[(58951981266903670,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,4421398595017775),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5636139641503715),(-1359848396685640,0),(-1076360310941549,-941815272073856)]),((577,416,1,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5386782896183584),(-1359848396685640,0),(-1076360310941549,-941815272073856)]),((577,419,0,0),[(59836260985907224,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-5381801554707744,-4528599289046014),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,419,1,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5118682529502308),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,419,2,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4448883413913735),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,422,2,0),[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-5381801554707744,-4314895920679910),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,422,5,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4724108114917541),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,422,8,0),[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4387666164322873),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,428,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4597327822239390),(-849905247928525,-679924198342820),(-1076360310941549,-538180155470775)]),((577,428,1,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4560942340129938),(-849905247928525,-679924198342820),(-1076360310941549,-538180155470775)]),((577,431,2,0),[(60720540704910780,61015300611245298),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5392703148109740),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]),((577,432,3,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4362265862424504),(-679924198342820,0),(-1076360310941549,-538180155470775)]),((577,434,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4350428961451893),(-679924198342820,0),(-1076360310941549,-538180155470775)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L407S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L407S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L407S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L407S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L407S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L407S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L408S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L408S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L408S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L415S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L415S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L415S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L416S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L416S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L416S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L419S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L419S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L419S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L419S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L419S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L419S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L419S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L419S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L419S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L422S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L422S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L422S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L422S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L422S5O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L422S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L422S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L422S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L422S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L428S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L428S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L428S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L428S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L428S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L428S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L431S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L431S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L431S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L432S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L432S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L432S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L434S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L434S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L434S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0003
