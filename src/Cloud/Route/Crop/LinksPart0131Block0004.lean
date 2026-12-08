import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0004
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,1724,3,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-5823425975319575,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((131,1724,4,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-2080892891570150),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((131,1724,5,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-1792808071758395),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((131,1724,7,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-2605516131298628),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((131,1738,1,0),[(61310060517579817,66026219018932111),(7074237752028440,14148475504056880),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,-1166691710827495),(-6799241983428197,-5439393586742557),(4305441243766194,6430498234722191)]),((131,1738,2,0),[(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,6315965571302666)]),((131,1738,3,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-6047338463608972,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,6430497514146250)]),((131,1738,4,0),[(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,-2088634038897644),(-6799241983428197,-5439393586742557),(4305441243766194,6430497514146250)]),((131,1907,0,0),[(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4177572881418069),(-10878787173485114,-8159090380113836),(0,1076360310941548)]),((131,1907,1,0),[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6119878122951014,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-5079199291425166),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((131,2193,0,0),[(60131020892241743,61310060517579817),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-20397725950284588),(-7454420072754518,-6458161865649292),(-19037877553598949,-16318180760227671),(-10441138170336355,-8610882487532389),(-6119317785085377,-5439393586742557),(0,1520841094581044)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L1724S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1724S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1724S2O0.localLedger at h
  simp at h
theorem linksP131L1724S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1724S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1724S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L1724S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1724S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1724S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L1724S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1724S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1724S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L1724S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1724S6O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1724S6O0.localLedger at h
  simp at h
theorem linksP131L1724S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1724S7O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1724S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L1738S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1738S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1738S0O0.localLedger at h
  simp at h
theorem linksP131L1738S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1738S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1738S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L1738S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1738S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1738S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L1738S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1738S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1738S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L1738S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1738S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1738S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L1738S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1738S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1738S5O0.localLedger at h
  simp at h
theorem linksP131L1760S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1760S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1760S0O0.localLedger at h
  simp at h
theorem linksP131L1907S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1907S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1907S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP131L1907S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1907S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1907S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP131L2193S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2193S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2193S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0004
