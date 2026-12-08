import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0024
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0024
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2318,5,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4053101314052894)]),((527,2318,6,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2983298244168796),(2152720621883097,3456604947727225)]),((527,2320,0,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-20057763851113179,-19717801751941769),(8610882487532388,10763603109415485),(-13598483966856393,-12918559768513574),(12916323731298582,14766323194868941),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2320,4,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(9561798453589248,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,16266771990337251),(-5439393586742557,-2719696793371279),(2493269855337927,4305441243766194)]),((527,2320,6,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14735968212804524),(-2719696793371279,0),(0,2152720621883097)]),((527,2320,12,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(9561798453589248,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,16266771990337251),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2320,15,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,16754778443079416),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2320,16,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(9892715027873088,10763603109415485),(-13598483966856393,-11216562910145423),(15069044353181679,15755197660313101),(-2719696793371279,-29746815970737),(2152720621883097,3675582931976905)]),((527,2320,20,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(9561798453589248,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,16266771990337251),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2320,24,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(9561798453589248,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,16266771990337251),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2320,25,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,16361653106710752),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2326,0,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,7958517471031995),(-20397725950284588,-19037877553598949),(10763603109415485,11518229145281448),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((527,2326,1,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(11839963420357033,12916323731298582),(-13598483966856393,-12238635570170754),(13173031792362462,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((527,2362,0,0),[(2358079250676146,3537118876014219),(312813950597507593,313035020527258482),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(8814791067140916,9687242798473936),(-13003550293306427,-12918559768513574),(12781778692430888,12916323731298582),(-5439393586742557,-4196996726466933),(2152720621883097,2821487152149107)]),((527,2362,1,0),[(3537118876014219,4716158501352293),(312813950597507593,313035020527258482),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(9072684475626720,9687242798473936),(-13088540818099279,-13003550293306427),(12781778692430888,12916323731298582),(-5439393586742557,-4451708071600022),(2152720621883097,2683602063653770)]),((527,2362,2,0),[(2358079250676146,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13258521867684984,-13088540818099279),(12781778692430888,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,2948647188347838)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2318S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2318S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2318S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2318S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2318S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2318S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2320S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2320S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2320S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2320S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2320S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2320S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2320S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2320S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2320S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2320S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2320S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2320S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2320S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2320S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2320S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2320S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2320S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2320S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2320S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2320S20O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2320S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2320S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2320S24O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2320S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2320S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2320S25O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2320S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2326S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2326S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2326S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2326S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2326S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2326S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2362S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2362S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2362S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2362S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2362S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2362S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2362S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2362S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2362S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0024
