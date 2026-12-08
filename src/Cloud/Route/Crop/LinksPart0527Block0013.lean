import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0013
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,1211,2,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,15827528352632433),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,3,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,16237107320023717),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,4,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10149492264227245),(-21757574346970227,-19037877553598949),(14082706315047654,15706592651406697),(-8159090380113836,-5439393586742557),(874234436209518,2152720621883097)]),((527,1211,5,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,16237100114264313),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,6,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10704980653785930),(-16318180760227671,-13598483966856393),(9172061265292248,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,7,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10734714499389740),(-16318180760227671,-13598483966856393),(10454468104657430,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,8,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10667591409391530),(-13598483966856393,-10878787173485114),(9116245452950469,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,9,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10703694425732353),(-13598483966856393,-10878787173485114),(9116248335254230,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,10,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16270807936179315),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,11,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16270800730419912),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,12,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,16304508552334914),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,13,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,16304501346575510),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,14,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(13176151886184304,16237100114264313),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,15,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10079777983147431),(-16318180760227671,-13598483966856393),(11858717850357285,12916323731298582),(-8157037819547665,-5439393586742557),(0,2152720621883097)]),((527,1211,16,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10736702568409247),(-13598483966856393,-10878787173485114),(10440279964391362,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,17,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16270800730419912),(-8159090380113836,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L1211S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L1211S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L1211S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L1211S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L1211S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L1211S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L1211S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L1211S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L1211S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L1211S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L1211S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L1211S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L1211S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L1211S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L1211S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L1211S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0013
