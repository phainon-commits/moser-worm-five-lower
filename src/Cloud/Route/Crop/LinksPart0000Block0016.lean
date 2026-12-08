import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0016
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,7657,5,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-14840826423648516,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((0,7806,2,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15864903185508025,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7806,4,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15661040002183740,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7806,6,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-11547175401382424,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-11302333064328769),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7838,0,0),[(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(10611356628042660,12379916066049770),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14163394967699446,-12916323731298583),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7838,1,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-14829510499080800,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7838,2,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-13482643097817109,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7838,4,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-9278107705861926),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7945,0,0),[(63668139768255964,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12132474017594599,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7945,5,0),[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11365936861434168,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7945,6,0),[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-10956677109184472,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7945,7,0),[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5289205384641184),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7947,5,0),[(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12454559933729091,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7947,6,0),[(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12045275681897422,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L7657S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7657S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7657S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L7806S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7806S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7806S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L7806S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7806S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7806S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L7806S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7806S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7806S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L7838S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7838S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7838S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L7838S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7838S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7838S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L7838S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7838S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7838S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L7838S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7838S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7838S3O0.localLedger at h
  simp at h
theorem linksP0L7838S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7838S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7838S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L7945S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7945S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7945S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L7945S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7945S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7945S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L7945S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7945S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7945S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L7945S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7945S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7945S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L7947S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7947S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7947S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L7947S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7947S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7947S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L7947S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7947S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7947S7O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0016
