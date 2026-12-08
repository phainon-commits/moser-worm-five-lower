import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0037
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0037
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11621,7,0),[(66026219018932111,75458536021636699),(37139748198149311,38908307636156421),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16105323348015572,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11624,0,0),[(66026219018932111,75458536021636699),(35371188760142201,36255468479145756),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8712890099956240),(-21757574346970227,-19037877553598949),(-15475839735715279,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2620199307235737)]),((0,11624,2,0),[(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16132245506300022,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,11624,3,0),[(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-16789433101780077,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,11630,0,0),[(66026219018932111,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-14785916375263794,-12916323731298583),(-16318180760227671,-13598483966856393),(-16722071501145601,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11630,2,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-11302459885694275),(-14256202987092476,-12916323731298583),(-15028184815058413,-13598483966856393),(-16509720653819589,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11630,3,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-16121792831708880,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11630,8,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-11330424717364456,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11630,9,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11125802046999011,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11681,0,0),[(70742377520284405,75458536021636699),(30949790165124426,31834069884127981),(7074237752028440,10611356628042660),(-21070835211599278,-20397725950284588),(-8610882487532389,-7534522176590841),(-19207858603184654,-19037877553598949),(-13185413809033971,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11681,1,0),[(70742377520284405,75458536021636699),(30065510446120871,31834069884127981),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7401607620932239),(-19377839652770359,-19037877553598949),(-13454503886769358,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,11681,2,0),[(70742377520284405,75458536021636699),(30065510446120871,31834069884127981),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-6952732765208311),(-19377839652770359,-19037877553598949),(-13454503886769358,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11681,3,0),[(70742377520284405,75458536021636699),(30065510446120871,31834069884127981),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-8610882487532389,-7250582830164086),(-19377839652770359,-19037877553598949),(-13454503886769358,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2851890412801529)]),((0,11681,4,0),[(70742377520284405,75458536021636699),(30065510446120871,31834069884127981),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7695634309948362),(-19377839652770359,-19037877553598949),(-13454503886769358,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3429602084937451)]),((0,11681,5,0),[(70742377520284405,75458536021636699),(30065510446120871,31834069884127981),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-6996872365012184),(-19377839652770359,-19037877553598949),(-13454503886769358,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2790296301993848)]),((0,11681,6,0),[(70742377520284405,75458536021636699),(30065510446120871,31834069884127981),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7582358330968858),(-19377839652770359,-19037877553598949),(-13454503886769358,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1224711764970894)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11621S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11621S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11621S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11624S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11624S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11624S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11624S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11624S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11624S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11624S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11624S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11624S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11630S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11630S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11630S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11630S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11630S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11630S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11630S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11630S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11630S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11630S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11630S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11630S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11630S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11630S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11630S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11681S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11681S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11681S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11681S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11681S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11681S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11681S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11681S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11681S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11681S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11681S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11681S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11681S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11681S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11681S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L11681S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11681S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11681S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L11681S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11681S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11681S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0037
