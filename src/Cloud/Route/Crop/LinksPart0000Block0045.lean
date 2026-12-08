import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0045
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0045
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11850,0,0),[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-14402603842051215,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((0,11850,1,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14798938623658328,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]),((0,11850,2,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13771840486880808),(-13005261537315836,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11850,4,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14374001300673800,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-632149022703755)]),((0,11850,5,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14807133733828262,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,11850,6,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14807133733828262,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((0,11850,7,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14774579553993807,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2190548697025188)]),((0,11850,8,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14751534814844537,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2224288944857507)]),((0,11850,9,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14339707650519269,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-666026900540687)]),((0,11850,10,0),[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14307422245510576,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-698719430955695)]),((0,11906,0,0),[(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(0,7074237752028440),(-18402357316358129,-16318180760227671),(-11640637703729318,-8610882487532389),(-10878787173485114,-10198862975142295),(-13185413809033971,-12916323731298583),(-2719696793371279,0),(-4221527293205266,-1111239068759667)]),((0,11906,1,0),[(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((0,11906,2,0),[(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((0,12006,1,0),[(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12507392561677700,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11850S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11850S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11850S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11850S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S3O0.localLedger at h
  simp at h
theorem linksP0L11850S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11850S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11850S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11850S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11850S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11850S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11850S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11850S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11850S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11906S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11906S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11906S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11906S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11906S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11906S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11906S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11906S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11906S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L12006S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L12006S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L12006S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L12353S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L12353S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L12353S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0045
