import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0041
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0041
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11807,21,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-12916323731298583,-10309877336460924),(-2719696793371279,0),(-2152720621883098,0)]),((0,11807,22,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-9097041383563420),(-2719696793371279,0),(-2152720621883098,0)]),((0,11807,23,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-12916323731298583,-10309877336460924),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11807,24,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-12916323731298583,-10309877336460924),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11807,25,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-9257193709768358),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11807,26,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-12916323731298583,-10461686834428150),(-2719696793371279,0),(-2152720621883098,0)]),((0,11807,27,0),[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-9097041383563420),(-2719696793371279,0),(-2152720621883098,0)]),((0,11810,0,0),[(73689976583629588,74279496396298625),(35371188760142201,35813328619643978),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-14450333351190058,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11810,2,0),[(73100456770960552,74279496396298625),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-14067394076314596,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11810,5,0),[(73100456770960552,74279496396298625),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-14139750709367781,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11810,6,0),[(73100456770960552,74279496396298625),(35371188760142201,36255468479145756),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-13987236488130864,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2332636184404816)]),((0,11810,7,0),[(73100456770960552,74279496396298625),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-14748888139415524,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-483056816607699)]),((0,11810,10,0),[(73100456770960552,74279496396298625),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-14668580671436194,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-563710161038412)]),((0,11816,0,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-8341792409797002),(-16998104958570491,-16318180760227671),(-14459112848447639,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-568812559272237)]),((0,11816,1,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-18725058604345705,-16318180760227671),(-13801266646558078,-12916323731298583),(-2719696793371279,-166894755279066),(-3516417794810288,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11807S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S21O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11807S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S22O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11807S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S23O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11807S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S24O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11807S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S25O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11807S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S26O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11807S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11807S27O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11807S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11810S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11810S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11810S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11810S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11810S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11810S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11810S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11810S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11810S4O0.localLedger at h
  simp at h
theorem linksP0L11810S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11810S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11810S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11810S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11810S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11810S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11810S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11810S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11810S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11810S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11810S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11810S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11816S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11816S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11816S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L11816S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11816S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11816S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0041
