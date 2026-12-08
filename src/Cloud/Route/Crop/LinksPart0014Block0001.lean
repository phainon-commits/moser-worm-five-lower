import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0014Block0001
import Cloud.Route.Crop.Target0014
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0014Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((14,553,6,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,9149062643003162),(-21160924497969257,-16318180760227671),(8610882487532388,11813126290033549),(-8159090380113836,-5439393586742557),(779732342780656,4305441243766194)]),((14,574,0,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,7074237752028440),(-21757574346970227,-20642391566088863),(13454503886769356,13467473533120244),(-19037877553598949,-16318180760227671),(11407941394726696,12916323731298582),(-8159090380113836,-5439393586742557),(2300839329883700,4305441243766194)]),((14,574,1,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13454503886769356),(-19037877553598949,-16318180760227671),(10789032954927410,12916323731298582),(-8159090380113836,-5439393586742557),(1712064655335135,4305441243766194)]),((14,574,2,0),[(16506554754733027,18864634005409174),(0,7074237752028440),(0,7074237752028440),(-19037877553598949,-16931664704347780),(12916323731298582,13544842492414708),(-18571681133132213,-16318180760227671),(11797277222224905,12916323731298582),(-7840380722547991,-5439393586742557),(2652380228733075,4305441243766194)]),((14,574,3,0),[(16506554754733027,18864634005409174),(0,7074237752028440),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(10183063176713574,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((14,574,4,0),[(16506554754733027,18864634005409174),(0,7074237752028440),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,14287765654432970),(-19441898358474117,-16318180760227671),(11356283305560906,12916323731298582),(-8159090380113836,-5439393586742557),(1002838506592769,4305441243766194)]),((14,574,5,0),[(16506554754733027,18864634005409174),(0,7074237752028440),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,16286763649227134),(-8159090380113836,-5439393586742557),(149117426253968,4305441243766194)]),((14,574,6,0),[(16506554754733027,18864634005409174),(0,7074237752028440),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,14590509150599860),(-19946965167180702,-16318180760227671),(12916323731298582,14994494286965980),(-8159090380113836,-5439393586742557),(1380145759918227,4305441243766194)]),((14,672,0,0),[(16506554754733027,17685594380071100),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-17226476821138916),(6458161865649291,6996342021120065),(-20386099277342583,-16318180760227671),(6506638612038307,8610882487532388),(-8159090380113836,-5439393586742557),(0,1726646230064651)]),((14,795,0,0),[(14148475504056880,18864634005409174),(0,3537118876014220),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(9915047837993263,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((14,795,1,0),[(14148475504056880,18864634005409174),(0,3537118876014220),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(9915047837993263,12916323731298582),(-5439393586742557,-2719696793371279),(737497945763146,4305441243766194)]),((14,795,3,0),[(14148475504056880,18864634005409174),(0,7074237752028440),(0,14148475504056880),(-21372020102007128,-16318180760227671),(12916323731298582,15961553315815157),(-16318180760227671,-10941085286986544),(12916323731298582,15791405880741219),(-5439393586742557,-2719696793371279),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0014.rows batchQueries = true := by native_decide
theorem linksP14L553S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L553S6O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L553S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP14L574S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L574S0O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L574S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP14L574S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L574S1O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L574S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP14L574S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L574S2O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L574S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP14L574S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L574S3O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L574S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP14L574S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L574S4O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L574S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP14L574S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L574S5O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L574S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP14L574S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L574S6O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L574S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP14L574S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L574S7O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L574S7O0.localLedger at h
  simp at h
theorem linksP14L672S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L672S0O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L672S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP14L795S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L795S0O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L795S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP14L795S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L795S1O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L795S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP14L795S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L795S3O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L795S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0014Block0001
