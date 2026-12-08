import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0031
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,10536,4,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16646208545566530,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]),((0,10536,5,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15216325031363622,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-174747591877319)]),((0,10611,0,0),[(63668139768255964,66026219018932111),(14148475504056880,21222713256085320),(7074237752028440,8842797190035550),(-19037877553598949,-16556764174663189),(-11837780795833626,-10763603109415486),(-18858722558982299,-16318180760227671),(-12916323731298583,-10791222064634282),(-1359848396685640,-679924198342820),(-2152720621883098,-954607476599423)]),((0,10611,1,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10122378432742653),(-1359848396685640,0),(-2152720621883098,0)]),((0,10611,2,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8838372635365769),(-1359848396685640,0),(-2152720621883098,0)]),((0,10657,0,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-12891405494704327,-10763603109415486),(-19037877553598949,-16318180760227671),(-16549978511032638,-12916323731298583),(-1359848396685640,-679924198342820),(-2152720621883098,-270000525436056)]),((0,10657,2,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21748988684640608,-16318180760227671),(-12916323731298583,-10516985993820677),(-1359848396685640,0),(-2152720621883098,0)]),((0,10657,3,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21674935095247829,-16318180760227671),(-12916323731298583,-10642887183851565),(-1359848396685640,0),(-2152720621883098,0)]),((0,10657,6,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9751392792142142),(-1359848396685640,0),(-2152720621883098,0)]),((0,11050,2,0),[(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12714423396835892,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((0,11050,3,0),[(56593902016227524,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12008144403689678,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((0,11102,2,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12380478962450578,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]),((0,11102,3,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12565192119583343,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]),((0,11102,5,0),[(61310060517579817,66026219018932111),(42445426512170641,49519664264199081),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-11754803593995190,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L10536S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10536S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10536S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L10536S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10536S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10536S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L10611S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10611S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10611S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L10611S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10611S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10611S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L10611S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10611S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10611S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L10657S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10657S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10657S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L10657S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10657S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10657S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L10657S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10657S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10657S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L10657S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10657S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10657S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11050S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11050S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11050S0O0.localLedger at h
  simp at h
theorem linksP0L11050S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11050S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11050S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11050S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11050S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11050S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11102S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11102S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11102S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S4O0.localLedger at h
  simp at h
theorem linksP0L11102S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0031
