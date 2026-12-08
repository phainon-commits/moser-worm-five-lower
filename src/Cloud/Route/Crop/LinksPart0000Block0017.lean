import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0017
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,7947,8,0),[(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-7020648488740940,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4715583701542855),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7947,9,0),[(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-6248500207732775,-4305441243766195),(-16318180760227671,-10878787173485114),(-8593176495525389,-5508045018310311),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,8233,0,0),[(63668139768255964,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12773132321578293,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,8233,5,0),[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12651486853051285,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,8233,6,0),[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12670166343153737,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,8233,7,0),[(61310060517579817,66026219018932111),(42445426512170641,56593902016227522),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11540901346669541,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,8233,8,0),[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5066508507963206),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,8524,0,0),[(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-16642192055274856,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]),((0,8524,1,0),[(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((0,8524,3,0),[(56593902016227524,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-354747461784063),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((0,8524,4,0),[(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15788779381438537,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((0,8524,8,0),[(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((0,8524,9,0),[(56593902016227524,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-1975931638366683),(-10878787173485114,0),(-17195801182781031,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((0,8524,10,0),[(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,0),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L7947S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7947S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7947S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L7947S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7947S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7947S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L8233S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8233S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8233S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L8233S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8233S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8233S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L8233S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8233S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8233S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L8233S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8233S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8233S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L8233S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8233S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8233S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L8524S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L8524S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L8524S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S2O0.localLedger at h
  simp at h
theorem linksP0L8524S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L8524S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L8524S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S7O0.localLedger at h
  simp at h
theorem linksP0L8524S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L8524S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L8524S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0017
