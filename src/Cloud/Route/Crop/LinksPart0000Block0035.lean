import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0035
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0035
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11469,0,0),[(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13454503886769358,-12916323731298583),(-18609453003350955,-16318180760227671),(-15069044353181680,-13691364404131429),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11469,1,0),[(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13454503886769358,-12916323731298583),(-18494182470168482,-16318180760227671),(-16198184690028190,-15069044353181680),(-5296211544509492,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11469,2,0),[(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13696984896466389,-12916323731298583),(-19037877553598949,-16318180760227671),(-16722578066031687,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11469,3,0),[(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13696984896466389,-12916323731298583),(-16318180760227671,-13598483966856393),(-16703944692789419,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11469,4,0),[(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13696984896466389,-12916323731298583),(-16318180760227671,-13598483966856393),(-16703944692789419,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11469,5,0),[(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13696984896466389,-12916323731298583),(-13598483966856393,-10878787173485114),(-15218749769402998,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11469,6,0),[(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13696984896466389,-12916323731298583),(-13598483966856393,-10878787173485114),(-15218749769402998,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11614,0,0),[(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19468142454798670),(-13601682243167765,-12916323731298583),(-21039325146302432,-19037877553598949),(-15938969024691790,-13268951979241990),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11614,1,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17097257378902582,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((0,11614,2,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13660229758899522,-12916323731298583),(-21757574346970227,-19037877553598949),(-16041860783794488,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((0,11614,3,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17097257378902582,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((0,11614,4,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17170478703084222,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((0,11614,5,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17170478703084222,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((0,11614,6,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17220686993457970,-12916323731298583),(-13598483966856393,-10878787173485114),(-16625995669862951,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((0,11614,7,0),[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17220686993457970,-12916323731298583),(-13598483966856393,-10878787173485114),(-16625995669862951,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((0,11616,0,0),[(66026219018932111,70742377520284405),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-21417612247798818,-21077650148627408),(-12916323731298583,-11839963420357035),(-21367079112783948,-19037877553598949),(-15578716362723229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11469S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11469S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11469S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11469S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11469S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11469S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11469S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11469S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11469S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11469S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11469S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11469S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11469S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11469S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11469S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11469S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11469S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11469S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11469S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11469S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11469S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11614S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11614S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11614S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11614S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11614S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11614S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11614S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11614S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11614S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11614S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11614S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11614S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11614S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11614S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11614S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11614S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11614S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11614S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11614S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11614S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11614S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L11614S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11614S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11614S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L11616S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11616S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11616S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0035
