import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0022
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2273,0,0),[(1179039625338073,2358079250676146),(311266461089251372,313035020527258482),(0,3537118876014220),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11295504166141794,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2273,1,0),[(1179039625338073,2358079250676146),(311266461089251372,313035020527258482),(0,3537118876014220),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11295504166141794,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2273,2,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10860363487841495,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2273,3,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10846824586497709,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2273,4,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10846824586497709,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2273,5,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10860363487841495,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2273,6,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10846824586497709,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2273,7,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10860363487841495,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2273,8,0),[(0,2358079250676146),(311266461089251372,313035020527258482),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10846824586497709,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2279,0,0),[(2358079250676146,4716158501352293),(312813950597507593,313035020527258482),(7074237752028440,8842797190035550),(-19207858603184654,-19037877553598949),(9552697759606242,9687242798473936),(-12238635570170754,-11558711371827934),(12178684552651121,12916323731298582),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]),((527,2279,1,0),[(2358079250676146,4716158501352293),(312813950597507593,313035020527258482),(7074237752028440,8842797190035550),(-19207858603184654,-19037877553598949),(9418152720738549,9552697759606242),(-12238635570170754,-11558711371827934),(12145849348199918,12916323731298582),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]),((527,2292,1,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,10635228902757215),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2292,4,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,10432150426632004),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2292,5,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,10635228902757215),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2292,7,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,10635228902757215),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2292,9,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,10635228902757215),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2273S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2273S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2273S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2273S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2273S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2273S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2273S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2273S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2273S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2273S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2273S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2273S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2273S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2273S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2273S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2273S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2273S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2273S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2273S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2273S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2273S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2273S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2273S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2273S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2273S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2273S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2273S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2279S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2279S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2279S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2279S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2279S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2279S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2292S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2292S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2292S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2292S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2292S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2292S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2292S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2292S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2292S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2292S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2292S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2292S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2292S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2292S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2292S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0022
