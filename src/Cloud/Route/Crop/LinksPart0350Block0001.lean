import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0350Block0001
import Cloud.Route.Crop.Target0350
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0350Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((350,671,5,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,16049251731214958),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((350,671,11,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(12916323731298582,16315534805374598),(-2719696793371279,0),(8721470718254277,12916323731298582),(0,2719696793371278),(0,4305441243766194)]),((350,671,12,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(12916323731298582,14386625791149245),(-3418740123212174,0),(12916323731298582,15262251659499636),(0,2719696793371278),(0,4305441243766194)]),((350,758,3,0),[(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8254781063556353),(-5439393586742557,0),(4621406587863104,8610882487532388),(0,2719696793371278),(0,2152720621883097)]),((350,761,6,0),[(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(0,3494557682507001),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]),((350,761,14,0),[(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,7712298349145574),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]),((350,761,17,0),[(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,3745606340135142),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]),((350,761,27,0),[(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(0,2626628285775802),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]),((350,761,28,0),[(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(0,5439393586742556),(0,1556915287884252),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]),((350,761,31,0),[(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,6840215552694028),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]),((350,761,32,0),[(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,6131493807109928),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]),((350,765,0,0),[(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,12745316649127772),(0,2719696793371278),(0,4305441243766194)]),((350,765,1,0),[(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,12833896328902657),(0,2719696793371278),(0,4305441243766194)]),((350,789,0,0),[(14148475504056880,15327515129394953),(155633230544625685,162707468296654125),(6189958033024885,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(-2719696793371279,0),(4356425594427730,8610882487532388),(0,1359848396685639),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0350.rows batchQueries = true := by native_decide
theorem linksP350L671S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L671S5O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L671S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP350L671S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L671S6O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L671S6O0.localLedger at h
  simp at h
theorem linksP350L671S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L671S7O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L671S7O0.localLedger at h
  simp at h
theorem linksP350L671S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L671S11O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L671S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP350L671S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L671S12O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L671S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP350L758S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L758S3O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L758S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP350L761S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L761S6O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L761S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP350L761S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L761S14O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L761S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP350L761S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L761S17O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L761S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP350L761S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L761S27O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L761S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP350L761S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L761S28O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L761S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP350L761S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L761S31O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L761S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP350L761S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L761S32O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L761S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP350L765S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L765S0O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L765S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP350L765S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L765S1O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L765S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP350L789S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P350L789S0O0.localLedger k = some b → Target0350.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P350L789S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0350Block0001
