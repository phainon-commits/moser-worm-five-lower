import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0001
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,823,0,0),[(68384298269608258,70742377520284405),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-9071049488817999),(-19037877553598949,-16318180760227671),(-15049079355601591,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]),((0,823,1,0),[(68384298269608258,70742377520284405),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-8655347787661312),(-21757574346970227,-19037877553598949),(-15468010678123058,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]),((0,823,3,0),[(66026219018932111,70742377520284405),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9063473353380852),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]),((0,991,1,0),[(66026219018932111,68384298269608258),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14212401337404641,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]),((0,1203,0,0),[(73100456770960552,75458536021636699),(28296951008113761,35371188760142201),(14148475504056880,17685594380071100),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14592996578746050,-12916323731298583),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]),((0,1203,1,0),[(73100456770960552,75458536021636699),(28296951008113761,35371188760142201),(14148475504056880,17685594380071100),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15144568638068773,-12916323731298583),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]),((0,1443,0,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14233038632337104,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((0,1443,1,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14164711459942519,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((0,1443,4,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10020724623105527),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((0,1443,5,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-9736212418806172),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((0,1498,0,0),[(63668139768255964,66026219018932111),(14148475504056880,21222713256085320),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12295732746678511,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L246S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S7O0.localLedger at h
  simp at h
theorem linksP0L823S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L823S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L823S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L823S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L823S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L823S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L823S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L823S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L823S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L991S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L991S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L991S0O0.localLedger at h
  simp at h
theorem linksP0L991S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L991S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L991S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L1203S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1203S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1203S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L1203S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1203S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1203S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L1203S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1203S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1203S2O0.localLedger at h
  simp at h
theorem linksP0L1443S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1443S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1443S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L1443S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1443S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1443S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L1443S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1443S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1443S2O0.localLedger at h
  simp at h
theorem linksP0L1443S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1443S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1443S3O0.localLedger at h
  simp at h
theorem linksP0L1443S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1443S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1443S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L1443S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1443S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1443S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L1498S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L1498S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L1498S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0001
