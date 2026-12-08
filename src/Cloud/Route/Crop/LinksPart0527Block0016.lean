import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0016
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,1748,1,0),[(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,12240474660114586),(-16318180760227671,-10878787173485114),(12916323731298582,17066921131812614),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]),((527,2111,0,0),[(0,2358079250676146),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9149062643003162),(-17168086008156196,-16998104958570491),(13189664846794237,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2111,1,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(15069044353181679,16233744392109967),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2111,2,0),[(0,2358079250676146),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(15069044353181679,16727845476155860),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2111,3,0),[(0,2358079250676146),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(9019057052415873,9687242798473936),(-17678029156913310,-16998104958570491),(15069044353181679,15850479416909453),(-2719696793371279,-858911388837353),(2152720621883097,3134651617565763)]),((527,2111,4,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(13051579438187475,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2111,5,0),[(0,2358079250676146),(314803579965265592,318340698841279812),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(12956613293853009,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2111,6,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(15069044353181679,16233744392109967),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2111,7,0),[(0,2358079250676146),(314803579965265592,318340698841279812),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(15069044353181679,16727845476155860),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2111,8,0),[(0,2358079250676146),(314803579965265592,318340698841279812),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(13408207603175928,15069044353181679),(-2719696793371279,0),(4305441243766194,6432984221716499)]),((527,2111,9,0),[(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(15069044353181679,15959338985950372),(-2719696793371279,0),(4305441243766194,5777696784991225)]),((527,2111,10,0),[(0,2358079250676146),(314803579965265592,318340698841279812),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(15069044353181679,16506063730922164),(-2719696793371279,0),(4305441243766194,6353011100973505)]),((527,2168,0,0),[(589519812669036,1179039625338073),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-17508048107327606),(8610882487532388,9687242798473936),(-16488161809813376,-16318180760227671),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3955917957549881)]),((527,2168,1,0),[(0,589519812669036),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-17508048107327606),(8610882487532388,9687242798473936),(-16488161809813376,-16318180760227671),(14007152486547006,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3938604679430388)]),((527,2179,0,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,3537118876014220),(-19037877553598949,-18977724954959996),(10779425515914333,10811906197002871),(-16373628358263916,-16318180760227671),(15023461439769226,15069044353181679),(-3800553858468764,-3107374935918644),(4249110940202984,4305441243766194)]),((527,2179,1,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-17678029156913310),(9002629362127106,10763603109415485),(-16998104958570491,-16318180760227671),(15069044353181679,16391209690633230),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L1748S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1748S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1748S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2111S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2111S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2111S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2111S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2111S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2111S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2111S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2111S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2111S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2111S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2111S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2111S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2111S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2168S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2168S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2168S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2168S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2168S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2168S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2179S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2179S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0016
