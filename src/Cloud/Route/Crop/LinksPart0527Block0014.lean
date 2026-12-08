import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0014
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,1211,18,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,16304501346575510),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,19,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(13292372138456197,16270800730419912),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,20,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,16304501346575510),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1236,0,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,10391340608248623),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-5779355685913967,-5439393586742557),(1076360310941548,2152720621883097)]),((527,1236,1,0),[(0,4716158501352293),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10480350471859914),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((527,1236,2,0),[(0,4716158501352293),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10498575278543987),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((527,1236,3,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10613762945493317),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((527,1258,0,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8610882487532388,10445816869917237),(-10878787173485114,-9518938776799475),(10856471657187507,12916323731298582),(-5779355685913967,-5439393586742557),(1076360310941548,2152720621883097)]),((527,1258,1,0),[(0,4716158501352293),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8610882487532388,10535023450760252),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((527,1258,2,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8610882487532388,10631987031601449),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((527,1258,3,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8610882487532388,10650211838285522),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((527,1258,4,0),[(0,4716158501352293),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,10545174204032375),(-10878787173485114,-8159090380113836),(11331919912440742,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((527,1258,5,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,10668435924393654),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((527,1258,6,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,10679838318074216),(-10878787173485114,-8159090380113836),(11200417685625285,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L1211S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L1211S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S19O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L1211S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S20O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L1236S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1236S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1236S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L1236S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1236S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1236S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L1236S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1236S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1236S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L1236S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1236S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1236S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L1236S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1236S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1236S6O0.localLedger at h
  simp at h
theorem linksP527L1258S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1258S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1258S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L1258S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1258S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1258S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L1258S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1258S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1258S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L1258S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1258S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1258S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L1258S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1258S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1258S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L1258S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1258S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1258S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L1258S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1258S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1258S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L1333S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1333S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1333S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0014
