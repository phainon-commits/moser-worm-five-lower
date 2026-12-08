import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0009
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,640,3,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-9675721509763213,-5439393586742557),(0,4305441243766194)]),((527,640,4,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(15607224508652453,16145404664123228),(-9467954966569894,-5439393586742557),(624157835524949,4305441243766194)]),((527,640,5,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(15607224508652453,16145404664123228),(-9453505977813409,-5439393586742557),(803790932278040,4305441243766194)]),((527,640,6,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,15607224508652453),(-9472815971863693,-5439393586742557),(421510263812084,4305441243766194)]),((527,640,7,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-9483363762478964,-5439393586742557),(611267452527504,4305441243766194)]),((527,640,10,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,14220829193603317),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]),((527,640,13,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-12634136104982891),(12916323731298582,15160262061474293),(-14562863534071269,-10878787173485114),(15069044353181679,16145404664123228),(-9632592878003692,-5439393586742557),(0,4305441243766194)]),((527,640,14,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-12696096268368284),(12916323731298582,13791117334437836),(-14564102924688721,-10878787173485114),(15069044353181679,16145404664123228),(-9063760863181064,-5439393586742557),(4305441243766194,8610882487532388)]),((527,640,21,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-12634314807816105),(12916323731298582,15160153254507296),(-14562704286788445,-10878787173485114),(15069044353181679,16145404664123228),(-5439393586742557,0),(0,4305441243766194)]),((527,640,22,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-12634313366664224),(12916323731298582,15160153975083236),(-14562703566212505,-10878787173485114),(15069044353181679,16145404664123228),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,645,0,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(16145404664123228,16683584819594002),(-9142861366460259,-5439393586742557),(1093616663561751,4305441243766194)]),((527,645,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(16145404664123228,16683584819594002),(-9423113525800091,-5439393586742557),(1186541416257123,4305441243766194)]),((527,645,2,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(16145404664123228,16683584819594002),(-8761770368871870,-5439393586742557),(0,4305441243766194)]),((527,645,3,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(16145404664123228,16683584819594002),(-8690416777527692,-5439393586742557),(0,4305441243766194)]),((527,645,9,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-12676333752627442),(12916323731298582,15134588661294520),(-14520541947364973,-10878787173485114),(16145404664123228,17221764975064777),(-10803232624408525,-5439393586742557),(0,4305441243766194)]),((527,645,10,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-12676407971949301),(12916323731298582,15134543985586216),(-14520469169194994,-10878787173485114),(16145404664123228,17221764975064777),(-9117368110265581,-5439393586742557),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L640S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L640S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L640S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L640S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L640S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L640S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L640S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L640S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L640S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S21O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L640S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S22O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L645S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L645S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L645S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L645S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L645S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L645S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L645S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L645S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L645S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L645S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L645S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L645S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L645S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L645S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L645S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L645S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L645S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L645S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0009
