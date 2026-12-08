import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0005
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,4707,2,0),[(56593902016227524,61310060517579817),(0,7074237752028440),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-3571286770366408,0),(-19037877553598949,-16318180760227671),(-4305441243766195,-889856522596941),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4707,4,0),[(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4193330436082284,0),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4707,6,0),[(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-890289588737109),(-16318180760227671,-13598483966856393),(-8275896100337287,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4707,11,0),[(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-3290489135039709,0),(-19037877553598949,-16318180760227671),(-4305441243766195,-1112063407635461),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4707,12,0),[(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-2627299141976295,0),(-21757574346970227,-19037877553598949),(-4305441243766195,-1796709990475548),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4728,0,0),[(56593902016227524,61310060517579817),(28296951008113761,30065510446120871),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-6458161865649292,-5381801554707744),(-21757574346970227,-19037877553598949),(-10450460981852982,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,5148,0,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-22437498545313047,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14878550735855193,-12916323731298583),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((0,5148,1,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-14450646081148183,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((0,5148,2,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8731991847559754),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((0,5212,0,0),[(56593902016227524,61310060517579817),(28296951008113761,30065510446120871),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-6458161865649292,-5381801554707744),(-21757574346970227,-19037877553598949),(-10450460981852982,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,5779,2,0),[(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655809904044852,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((0,5779,3,0),[(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655835124202765,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((0,5779,4,0),[(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655809904044852,-12916323731298583),(-16318180760227671,-10878787173485114),(-16695861992466185,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((0,5779,5,0),[(56593902016227524,66026219018932111),(42445426512170641,56593902016227522),(7074237752028440,14148475504056880),(-21757574346970227,-19279900637285868),(-13179269097702386,-12916323731298583),(-21757574346970227,-16318180760227671),(-14273799451556538,-10985213357575371),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L4707S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4707S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4707S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L4707S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4707S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4707S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L4707S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4707S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4707S5O0.localLedger at h
  simp at h
theorem linksP0L4707S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4707S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4707S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L4707S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4707S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4707S7O0.localLedger at h
  simp at h
theorem linksP0L4707S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4707S11O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4707S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L4707S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4707S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4707S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L4728S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4728S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4728S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L5148S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5148S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5148S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L5148S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5148S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5148S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L5148S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5148S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5148S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L5212S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5212S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5212S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L5779S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5779S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5779S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L5779S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5779S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5779S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L5779S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5779S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5779S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L5779S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5779S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5779S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0005
