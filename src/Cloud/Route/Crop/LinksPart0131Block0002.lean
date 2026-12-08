import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0002
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,1008,0,0),[(61310060517579817,66026219018932111),(28296951008113761,29181230727117316),(224607048626902978,226375608064910089),(-22097536446141637,-21757574346970227),(-7144968014582696,-6458161865649292),(-20397725950284588,-19037877553598949),(-10183313937140827,-9687242798473938),(-5439393586742557,-4079545190056918),(0,569013599959604)]),((131,1008,1,0),[(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-7534522176590841,-6458161865649292),(-19037877553598949,-17678029156913310),(-10369275131802329,-8628645405038677),(-5439393586742557,-4079545190056918),(0,1429901528601418)]),((131,1023,0,0),[(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5381801554707744,-4305441243766195),(-21757574346970227,-19037877553598949),(-6458161865649292,-4418815221073589),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)]),((131,1023,1,0),[(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6242030156364110,-4305441243766195),(-19037877553598949,-16318180760227671),(-7498243339720565,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4048044312103312)]),((131,1023,2,0),[(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5936201874596455,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-5046467849909377),(-5439393586742557,-4079545190056918),(2152720621883097,3680978604618465)]),((131,1023,3,0),[(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6242030156364110,-4305441243766195),(-19037877553598949,-16318180760227671),(-8355488756983761,-4989424896741132),(-5439393586742557,-4079545190056918),(2152720621883097,4048044312103312)]),((131,1023,4,0),[(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6242030156364110,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-5494789303311094),(-5439393586742557,-4079545190056918),(2152720621883097,4048044312103312)]),((131,1023,5,0),[(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6242030156364110,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5838694258920270),(-5439393586742557,-4079545190056918),(2152720621883097,4048044312103312)]),((131,1255,0,0),[(56593902016227524,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-5879736102756454,-1031870511230651),(-8159090380113836,-5439393586742557),(2152720621883097,3229080932824645)]),((131,1255,1,0),[(56593902016227524,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(-7645766131418474,-324051647299846),(-8159090380113836,-5439393586742557),(2152720621883097,3229080932824645)]),((131,1255,2,0),[(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4163760881792880,-2152720621883098),(-21757574346970227,-10878787173485114),(-8349399169711616,-1589065224616153),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L1004S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1004S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1004S3O0.localLedger at h
  simp at h
theorem linksP131L1008S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1008S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1008S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L1008S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1008S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1008S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L1008S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1008S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1008S2O0.localLedger at h
  simp at h
theorem linksP131L1008S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1008S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1008S3O0.localLedger at h
  simp at h
theorem linksP131L1008S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1008S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1008S4O0.localLedger at h
  simp at h
theorem linksP131L1008S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1008S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1008S5O0.localLedger at h
  simp at h
theorem linksP131L1023S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1023S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1023S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L1023S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1023S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1023S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L1023S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1023S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1023S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L1023S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1023S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1023S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L1023S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1023S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1023S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L1023S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1023S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1023S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L1255S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1255S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1255S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP131L1255S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1255S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1255S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP131L1255S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1255S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1255S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0002
