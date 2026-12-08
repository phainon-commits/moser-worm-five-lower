import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0044
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0044
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11836,5,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-13439340807255956,-12916323731298583),(-4846417954461581,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11836,7,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-14071037308269153,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-904160675589410)]),((0,11836,8,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-14473439339294260,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11836,9,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-14438563463779903,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2498380900483037)]),((0,11836,10,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-13986112389663873,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-973137086906276)]),((0,11840,0,0),[(74869016208967662,75458536021636699),(35371188760142201,35813328619643978),(3537118876014220,5305678314021330),(-18357953355256130,-17678029156913310),(-8610882487532389,-8341792409797002),(-16318180760227671,-15638256561884852),(-13867868039575454,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((0,11840,1,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-13873470517511903,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((0,11841,1,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-14375133325476136,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((0,11846,0,0),[(74869016208967662,75458536021636699),(35371188760142201,35813328619643978),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-8341792409797002),(-15638256561884852,-14958332363542032),(-13643337297129211,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1172194749284171)]),((0,11846,1,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2603664251131853)]),((0,11846,2,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-14052940043526528,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((0,11846,3,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-14024230136333996,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-1108426660864366)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11836S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11836S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S6O0.localLedger at h
  simp at h
theorem linksP0L11836S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11836S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11836S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11836S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11836S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S12O0.localLedger at h
  simp at h
theorem linksP0L11840S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11840S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11840S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11840S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11840S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11840S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11841S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11841S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11841S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11845S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11845S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11845S0O0.localLedger at h
  simp at h
theorem linksP0L11845S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11845S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11845S1O0.localLedger at h
  simp at h
theorem linksP0L11846S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11846S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11846S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11846S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11846S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11846S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11846S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11846S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11846S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11846S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11846S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11846S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0044
