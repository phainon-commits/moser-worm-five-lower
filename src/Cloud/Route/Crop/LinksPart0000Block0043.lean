import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0043
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0043
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11834,1,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14260965994058383,-12916323731298583),(-2719696793371279,-1359848396685640),(-4082381196814266,-2152720621883098)]),((0,11834,3,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14454902523228003,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-265625188326073)]),((0,11834,5,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-13957057326595899,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11834,7,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14020814606376598,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-937653765874179)]),((0,11834,8,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14456711889414295,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,11834,9,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14421836734475879,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2498380900483037)]),((0,11834,10,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-13930450780573335,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-973135645754395)]),((0,11834,11,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-13755354429940872,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-1012715441007548)]),((0,11836,0,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-14108801252152551,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11836,1,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-13432439130899003,-12916323731298583),(-5137360578452880,-2738695858903288),(-2152720621883098,-1586293889549455)]),((0,11836,2,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-14473439339294260,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-198727638597201)]),((0,11836,3,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-14327613503935944,-12916323731298583),(-2719696793371279,0),(-4177050463861295,-2152720621883098)]),((0,11836,4,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-14471629973107968,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-265625188326073)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11834S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11834S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S2O0.localLedger at h
  simp at h
theorem linksP0L11834S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11834S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S4O0.localLedger at h
  simp at h
theorem linksP0L11834S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11834S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S6O0.localLedger at h
  simp at h
theorem linksP0L11834S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11834S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11834S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11834S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11834S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S11O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11836S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11836S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11836S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11836S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11836S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11836S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11836S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0043
