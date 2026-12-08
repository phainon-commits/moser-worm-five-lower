import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0034
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0034
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11276,7,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-11446317828159416),(-2719696793371279,0),(-2152720621883098,-678054754137498)]),((0,11276,8,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10064563022166321),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11276,9,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10064563022166321),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11276,10,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-11275195453838145),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11276,11,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10283696650819123),(-2719696793371279,0),(-2152720621883098,0)]),((0,11276,12,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-5517445652028499)]),((0,11279,0,0),[(66026219018932111,70742377520284405),(27412671289110205,28296951008113761),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-17848010206499015,-17678029156913310),(-12916323731298583,-11219046735411910),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]),((0,11279,3,0),[(66026219018932111,70742377520284405),(26528391570106650,28296951008113761),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-126387578790644)]),((0,11279,5,0),[(66026219018932111,70742377520284405),(26528391570106650,28296951008113761),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10953766702961279),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11279,8,0),[(66026219018932111,70742377520284405),(26528391570106650,28296951008113761),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10953771746992861),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11359,0,0),[(66026219018932111,70742377520284405),(12379916066049770,14148475504056880),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7673908945345927,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5360230393356548),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((0,11375,9,0),[(66026219018932111,75458536021636699),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,-30388128557674)]),((0,11451,0,0),[(66026219018932111,66615738831601147),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19503336824878675),(-13050868770166277,-12916323731298583),(-18697915454427540,-18357953355256130),(-15880707577608364,-15069044353181680),(-3923153369540835,-2719696793371279),(-4305441243766195,-2447200553165718)]),((0,11463,2,0),[(66026219018932111,68384298269608258),(33602629322135091,35371188760142201),(10611356628042660,14148475504056880),(-20397725950284588,-19259011861350213),(-13454503886769358,-12916323731298583),(-18357953355256130,-17678029156913310),(-15825417065127121,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3715377458860290)]),((0,11466,1,0),[(66026219018932111,68384298269608258),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-13306490382856050,-12916323731298583),(-17678029156913310,-16318180760227671),(-15069044353181680,-13782501407918720),(-4914369706791228,-2719696793371279),(-4305441243766195,-3148372824622464)]),((0,11466,3,0),[(66026219018932111,68384298269608258),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-13454503886769358,-12916323731298583),(-17678029156913310,-16318180760227671),(-15069044353181680,-13195678053016702),(-2719696793371279,0),(-4305441243766195,-2555403677524951)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11276S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11276S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11276S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11276S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11276S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S11O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11276S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11279S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11279S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11279S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11279S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11279S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11279S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11279S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11279S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11279S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11279S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11279S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11279S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11359S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11359S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11359S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11375S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11375S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11375S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11451S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11451S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11451S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11463S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11463S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11463S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L11466S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11466S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11466S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L11466S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11466S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11466S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0034
