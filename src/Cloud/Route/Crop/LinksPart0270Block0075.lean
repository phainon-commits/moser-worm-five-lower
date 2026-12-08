import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0075
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0075
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,27520,7,0),[(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1598673384205171,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]),((270,27520,8,0),[(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(2217663249085720,5835295302209502),(-21757574346970227,-16318180760227671),(8610882487532388,10441947377117401),(-5439393586742557,0),(0,2152720621883097)]),((270,27520,9,0),[(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(552789832661964,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]),((270,27520,11,0),[(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(997725299719838,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]),((270,27520,14,0),[(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(2134640650963040,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]),((270,27520,15,0),[(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1505057599182975,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L27520S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27520S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27520S6O0.localLedger at h
  simp at h
theorem linksP270L27520S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27520S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27520S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L27520S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27520S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27520S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L27520S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27520S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27520S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L27520S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27520S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27520S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L27520S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27520S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27520S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L27520S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27520S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27520S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L27520S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L27520S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L27520S17O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0075
