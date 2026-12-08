import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0003
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,1463,1,0),[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-1187182728844061,0),(-28666062308287370,-21757574346970227),(-4021259783823474,-1423161981831049),(-8159090380113836,-5439393586742557),(4305441243766194,6034257127987327)]),((131,1510,0,0),[(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-5533181589414503,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]),((131,1510,1,0),[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-1391521492288996,0),(-21757574346970227,-10878787173485114),(-6108117603028084,-1211655649507162),(-8159090380113836,-5439393586742557),(4305441243766194,6204013290325639)]),((131,1720,1,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-5943381693266394,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6105475971630653)]),((131,1720,2,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1633550700871409,-1076360310941549),(-21757574346970227,-16993335916781081),(-4305441243766195,-3071178965281513),(-8159090380113836,-5439393586742557),(4305441243766194,5708674256814175)]),((131,1720,3,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,-2699833757286753),(-8159090380113836,-5439393586742557),(4305441243766194,6105475971630653)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L1449S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1449S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1449S0O0.localLedger at h
  simp at h
theorem linksP131L1463S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1463S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1463S0O0.localLedger at h
  simp at h
theorem linksP131L1463S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1463S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1463S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L1481S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1481S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1481S0O0.localLedger at h
  simp at h
theorem linksP131L1510S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1510S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1510S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L1510S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1510S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1510S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L1535S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1535S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1535S0O0.localLedger at h
  simp at h
theorem linksP131L1535S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1535S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1535S1O0.localLedger at h
  simp at h
theorem linksP131L1535S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1535S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1535S2O0.localLedger at h
  simp at h
theorem linksP131L1535S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1535S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1535S3O0.localLedger at h
  simp at h
theorem linksP131L1720S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1720S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1720S0O0.localLedger at h
  simp at h
theorem linksP131L1720S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1720S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1720S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L1720S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1720S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1720S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L1720S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1720S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1720S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L1724S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1724S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1724S0O0.localLedger at h
  simp at h
theorem linksP131L1724S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1724S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1724S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0003
