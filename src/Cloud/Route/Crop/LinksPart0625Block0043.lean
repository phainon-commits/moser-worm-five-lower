import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0043
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0043
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,6428,7,0),[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-5436597031517945,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,6428,12,0),[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6433196791618911,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,6436,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(4759469388399736,5439393586742556),(-4956901701672115,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,6436,2,0),[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(4759469388399736,5439393586742556),(-5299341005818560,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,6436,4,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(4759469388399736,5439393586742556),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-4404299939330589),(0,1359848396685639),(-1076360310941549,0)]),((625,6437,0,0),[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(4759469388399736,5439393586742556),(-5888586937032133,-5381801554707744),(0,679924198342819),(-6458161865649292,-5458322396120379),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,6437,1,0),[(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(4759469388399736,5439393586742556),(-5898239772329453,-5381801554707744),(0,679924198342819),(-6458161865649292,-5445550908153097),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,6437,10,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(4079545190056917,4759469388399736),(-5057543102113008,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,6437,11,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(4759469388399736,5439393586742556),(-5117157790812466,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,6454,0,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-4406320434267412),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,6467,1,0),[(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-6054526749046212,-5919981710178518),(2719696793371278,3949122926432104),(-6458161865649292,-6323616826781599),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,6476,12,0),[(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(9518938776799473,10198862975142293),(-6189071787913905,-5919981710178518),(4079545190056917,5272267526586629),(-6458161865649292,-6189071787913905),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,6481,7,0),[(62489100142917890,63668139768255964),(334257733783343802,335142013502347357),(0,3537118876014220),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(0,2457287175179148),(-4141494364659220,-2152720621883098)]),((625,6484,11,0),[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5791983644161125,-5381801554707744),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,5343107347285316),(-4276666484739029,-2152720621883098)]),((625,6487,4,0),[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(-5672617357333536,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L6428S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6428S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6428S2O0.localLedger at h
  simp at h
theorem linksP625L6428S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6428S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6428S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L6428S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6428S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6428S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L6436S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6436S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6436S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L6436S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6436S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6436S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L6436S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6436S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6436S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L6437S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6437S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6437S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L6437S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6437S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6437S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L6437S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6437S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6437S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L6437S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6437S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6437S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L6454S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6454S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6454S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L6467S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6467S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6467S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L6476S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6476S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6476S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L6481S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6481S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6481S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L6484S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6484S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6484S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L6487S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6487S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6487S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0043
