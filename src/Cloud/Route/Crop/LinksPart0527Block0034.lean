import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0034
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0034
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2613,27,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11571705247544815),(-14958332363542032,-13598483966856393),(12916323731298582,14738939867982648),(-5439393586742557,-2719696793371279),(4305441243766194,5912562660296372)]),((527,2613,28,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11820141817389081),(-14985242812467451,-14958332363542032),(15069044353181679,15072265327635175),(-5439393586742557,-4065020360682707),(4305441243766194,5038571778754702)]),((527,2613,29,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12874351623923371),(-14958332363542032,-13598483966856393),(15069044353181679,16041585523785263),(-5439393586742557,-2719696793371279),(4305441243766194,6077692004521509)]),((527,2624,2,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11711012752946461),(-15314051702125681,-13598483966856393),(14137267604677233,15069044353181679),(-5439393586742557,-2719696793371279),(1113453398624452,2152720621883097)]),((527,2624,12,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12528432658560834),(-16318180760227671,-13598483966856393),(13597868234715337,15069044353181679),(-5439393586742557,-2719696793371279),(398996589130874,2152720621883097)]),((527,2624,18,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16699915232130819),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2624,19,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16655677633999054),(-2719696793371279,0),(2152720621883097,4189608661350226)]),((527,2624,28,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17207209341069116),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2624,29,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16185056516970420),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2624,30,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12435560507909110),(-16080009515230048,-13598483966856393),(15069044353181679,16169982068297685),(-5439393586742557,-2927847043252849),(4305441243766194,5708349997641004)]),((527,2626,0,0),[(0,4716158501352293),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10753977656003900),(-13598483966856393,-12238635570170754),(11905063853690599,12916323731298582),(-5439393586742557,-2719696793371279),(741197382641053,2152720621883097)]),((527,2626,3,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10918328778213426,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]),((527,2626,10,0),[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10092112802094843),(-13598483966856393,-10878787173485114),(11038494904334836,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2613S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S26O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S26O0.localLedger at h
  simp at h
theorem linksP527L2613S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S27O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2613S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S28O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2613S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S29O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2613S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S30O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S30O0.localLedger at h
  simp at h
theorem linksP527L2624S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2624S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2624S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2624S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2624S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2624S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2624S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2624S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2624S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2624S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2624S19O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2624S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2624S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2624S27O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2624S27O0.localLedger at h
  simp at h
theorem linksP527L2624S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2624S28O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2624S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2624S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2624S29O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2624S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2624S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2624S30O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2624S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2626S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2626S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2626S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2626S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2626S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2626S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2626S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2626S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2626S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0034
