import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0023
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2292,10,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,10600334292268408),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2292,11,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,9827555507312412),(-13598483966856393,-10878787173485114),(11545783248665610,12916323731298582),(-2719696793371279,0),(4305441243766194,6103799911993331)]),((527,2301,6,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9399627073599369),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2301,7,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9353039677326028),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2301,10,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9547404228604233),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-2719696793371279,0),(4305441243766194,5871105764718531)]),((527,2301,11,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9513994725128547),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(4305441243766194,5922466976596886)]),((527,2303,12,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-2719696793371279,0),(4305441243766194,6126260264054953)]),((527,2303,13,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(4305441243766194,6227138733980231)]),((527,2304,4,0),[(2358079250676146,3537118876014219),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4069624840941731)]),((527,2304,5,0),[(2358079250676146,3537118876014219),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3338904632473792)]),((527,2305,2,0),[(3537118876014219,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4303118106934412)]),((527,2305,3,0),[(3537118876014219,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3742304661176324)]),((527,2311,1,0),[(4716158501352293,7074237752028440),(313919300246262037,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4027004935796118)]),((527,2315,2,0),[(0,4716158501352293),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4246039124969148)]),((527,2318,0,0),[(4716158501352293,9432317002704587),(313477160386760259,313919300246262037),(0,3537118876014220),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2693227517065356,4305441243766194)]),((527,2318,1,0),[(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(0,3537118876014220),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2870251408338333,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2292S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2292S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2292S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2292S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2292S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2292S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2301S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2301S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2301S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2301S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2301S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2301S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2301S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2301S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2301S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2301S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2301S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2301S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2303S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2303S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2303S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2303S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2303S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2303S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2304S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2304S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2304S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2304S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2304S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2304S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2305S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2305S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2305S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2305S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2305S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2305S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2311S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2311S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2311S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2315S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2315S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2315S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2318S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2318S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2318S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2318S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2318S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2318S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0023
