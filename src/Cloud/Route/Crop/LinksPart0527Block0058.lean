import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0058
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0058
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,5013,27,0),[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(267936075366869,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,28,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(44659855632826,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,31,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(2156903565216998,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16194661073679735),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,33,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1290616361053923,8610882487532388),(-5439393586742557,0),(8610882487532388,16964039460773082),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,34,0),[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(2903382048925092,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15328240562967690),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,35,0),[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(898379494819747,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5037,0,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(11839963420357033,12378143575827807),(-19037877553598949,-16318180760227671),(13193677734206209,15069044353181679),(-5439393586742557,-4079545190056918),(1883630544147709,2152720621883097)]),((527,5037,1,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,16891218056238352),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,5037,2,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,16905437901845797),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,5037,3,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,16325400210574330),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,5037,4,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,16916694739186402),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,5037,5,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,16328181633704194),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,5037,6,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,16926155180707641),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,5037,7,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15794758720591804),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,5037,8,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(13112955214485220,16905437901845797),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,5037,9,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,16937690160361233),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L5013S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S27O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L5013S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S28O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L5013S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S31O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L5013S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S33O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L5013S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S34O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S34O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L5013S35O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S35O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S35O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L5037S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L5037S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L5037S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L5037S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L5037S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L5037S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L5037S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L5037S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L5037S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L5037S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0058
