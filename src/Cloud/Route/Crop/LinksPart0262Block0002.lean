import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0262Block0002
import Cloud.Route.Crop.Target0262
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0262Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((262,142,2,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-10878787173485114,-9518938776799475),(0,3665680056828273),(-5439393586742557,0),(0,4305441243766194)]),((262,143,0,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-10878787173485114,-8159090380113836),(0,2801497654987045),(-5439393586742557,0),(0,2893530334668227)]),((262,143,1,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(0,2402650225075829),(-5439393586742557,0),(0,2782807356245487)]),((262,144,0,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-538180155470775,0),(-10878787173485114,-6022234318422098),(432228830925226,3433774940208188),(-5439393586742557,0),(0,4305441243766194)]),((262,144,1,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-538180155470775,0),(-10878787173485114,-5439393586742557),(359957946408945,3949544463357226),(-5439393586742557,0),(0,4305441243766194)]),((262,144,3,0),[(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-5439393586742557,-400375771480760),(0,2791426885644304),(-5439393586742557,0),(0,4305441243766194)]),((262,158,2,0),[(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,3943091705811130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((262,158,3,0),[(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,3445373330544533),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((262,158,6,0),[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4092826665646004),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((262,158,7,0),[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,3608209802127383),(-10878787173485114,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0262.rows batchQueries = true := by native_decide
theorem linksP262L142S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L142S2O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L142S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP262L143S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L143S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L143S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP262L143S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L143S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L143S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP262L144S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L144S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L144S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP262L144S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L144S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L144S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP262L144S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L144S3O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L144S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP262L158S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L158S2O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L158S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP262L158S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L158S3O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L158S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP262L158S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L158S6O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L158S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP262L158S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L158S7O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L158S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0262Block0002
