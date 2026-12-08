import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0002
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,1510,0,0),[(64847179393594037,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12137853116989530,-10763603109415486),(-6119317785085377,-5439393586742557),(-2421810699618486,-2152720621883098)]),((0,1514,0,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6266800674890588,-4305441243766195),(-19037877553598949,-16318180760227671),(-9245560011210935,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((0,1514,1,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-17731774934722363),(-6458161865649292,-5867314094120255),(-21054927777139465,-19037877553598949),(-10322725205477887,-9572231672630000),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((0,2061,1,0),[(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-21347947821566878,-16318180760227671),(-15304908314018208,-12916323731298583),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098)]),((0,2075,0,0),[(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11116902934135327,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]),((0,2075,1,0),[(70742377520284405,75458536021636699),(14148475504056880,21222713256085320),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11795713572434283,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]),((0,2075,2,0),[(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((0,2102,0,0),[(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-5402593052891446),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098)]),((0,2102,1,0),[(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-5284427245580529),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098)]),((0,2163,0,0),[(70742377520284405,73100456770960552),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5381801554707744),(-19037877553598949,-16318180760227671),(-11356672416568711,-8784575156232992),(-9518938776799475,-8159090380113836),(-2152720621883098,0)]),((0,2163,1,0),[(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11607909144517291,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((0,2591,1,0),[(70152857707615368,70742377520284405),(28296951008113761,31834069884127981),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-10763603109415486,-9509065985696352),(-19037877553598949,-17678029156913310),(-14489924675658257,-12916323731298583),(-5779355685913967,-5439393586742557),(-4574531321501583,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L1510S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1510S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1510S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L1514S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1514S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1514S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L1514S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1514S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1514S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L1514S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1514S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1514S2O0.localLedger at h
  simp at h
theorem linksP0L1514S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1514S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1514S3O0.localLedger at h
  simp at h
theorem linksP0L2061S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2061S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2061S0O0.localLedger at h
  simp at h
theorem linksP0L2061S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2061S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2061S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L2075S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2075S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2075S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L2075S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2075S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2075S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L2075S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2075S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2075S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L2102S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2102S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2102S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L2102S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2102S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2102S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L2163S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2163S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2163S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L2163S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2163S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2163S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L2591S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2591S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2591S0O0.localLedger at h
  simp at h
theorem linksP0L2591S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2591S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2591S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0002
