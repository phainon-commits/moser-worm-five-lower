import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0042
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0042
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11816,2,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-14921219640164752,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-343645548270639)]),((0,11816,3,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-13887255855827299,-12916323731298583),(-5285556388079104,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11816,5,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-18484099451034754,-16318180760227671),(-14432489729178446,-12916323731298583),(-5161090585321451,-2719696793371279),(-2152720621883098,-1035277394276764)]),((0,11816,6,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-14921219640164752,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11816,7,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-14921219640164752,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2618009476952924)]),((0,11816,8,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-18357796900205074,-16318180760227671),(-14332856414478143,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-1099093040708634)]),((0,11818,0,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8072702332061615,-7803612254326228),(-19029955901998389,-16318180760227671),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11818,2,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-14660628395358168,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,11818,3,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-13434215350592038,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11818,5,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-14416396386126015,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-425651413741444)]),((0,11818,6,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-14348313488975219,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-514048067227472)]),((0,11819,1,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-10840516664715629),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11819,3,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-10788575389205269),(-2719696793371279,0),(-2152720621883098,0)]),((0,11834,0,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-14092013273893594,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11816S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11816S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11816S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11816S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11816S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11816S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11816S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11816S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11816S4O0.localLedger at h
  simp at h
theorem linksP0L11816S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11816S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11816S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11816S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11816S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11816S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11816S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11816S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11816S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11816S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11816S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11816S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11818S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11818S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11818S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11818S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11818S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11818S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11818S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11818S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11818S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11818S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11818S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11818S4O0.localLedger at h
  simp at h
theorem linksP0L11818S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11818S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11818S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11818S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11818S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11818S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11819S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11819S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11819S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11819S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11819S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11819S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11834S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11834S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11834S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0042
