import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0258Block0002
import Cloud.Route.Crop.Target0258
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0258Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((258,1024,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9202471731704074),(-5439393586742557,0),(0,2685095097002236)]),((258,1024,1,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9212813437600398),(-5439393586742557,0),(0,4250771867745559)]),((258,1024,2,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]),((258,1024,3,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9470817814781020),(-5439393586742557,0),(0,4227378369841146)]),((258,1031,0,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-21757574346970227,-16318180760227671),(-12741006163852424,-10373744864360501),(-5439393586742557,0),(0,2685095097002236)]),((258,1354,0,0),[(60131020892241743,61310060517579817),(148558992792597245,152096111668611465),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12703133413002029,-10763603109415486),(-5779355685913967,-5439393586742557),(0,2117524090075272)]),((258,1354,1,0),[(60131020892241743,61310060517579817),(148558992792597245,152096111668611465),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12589007874988818,-10763603109415486),(-5779355685913967,-5439393586742557),(0,2152720621883097)]),((258,1354,2,0),[(56593902016227524,61310060517579817),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12347510451450405,-10763603109415486),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((258,1354,3,0),[(56593902016227524,61310060517579817),(148558992792597245,152096111668611465),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8197935548195772,-6458161865649292),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((258,1354,4,0),[(56593902016227524,61310060517579817),(148558992792597245,152096111668611465),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12825239329554940,-10763603109415486),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((258,1354,5,0),[(56593902016227524,61310060517579817),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12357773614569227,-10763603109415486),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((258,1495,0,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-12183763171878915,-8610882487532389),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((258,1495,1,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-20816606652346242),(-6871324257192082,-6458161865649292),(-19915663348330626,-19037877553598949),(-11763612634866327,-11470008923927206),(-6119317785085377,-5439393586742557),(0,425992966737184)]),((258,1495,2,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-12536005911694221,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4195663660977233)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0258.rows batchQueries = true := by native_decide
theorem linksP258L1024S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1024S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1024S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP258L1024S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1024S1O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1024S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP258L1024S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1024S2O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1024S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP258L1024S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1024S3O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1024S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP258L1031S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1031S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1031S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP258L1031S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1031S1O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1031S1O0.localLedger at h
  simp at h
theorem linksP258L1354S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1354S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1354S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP258L1354S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1354S1O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1354S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP258L1354S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1354S2O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1354S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP258L1354S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1354S3O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1354S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP258L1354S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1354S4O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1354S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP258L1354S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1354S5O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1354S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP258L1354S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1354S6O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1354S6O0.localLedger at h
  simp at h
theorem linksP258L1495S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP258L1495S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S1O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP258L1495S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S2O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0258Block0002
