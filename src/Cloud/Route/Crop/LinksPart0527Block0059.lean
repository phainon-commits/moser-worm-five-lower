import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0059
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0059
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,5037,10,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(13063070462708703,16934361099516680),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((527,5042,0,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12378143575827807),(-19037877553598949,-16318180760227671),(12916323731298582,16282720497625666),(-4079545190056918,-2719696793371279),(1883630544147709,2152720621883097)]),((527,5042,3,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-15935717786048799,-10878787173485114),(12927221721820878,17221764975064777),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]),((527,5042,4,0),[(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-15823654536376954,-10878787173485114),(10776930161432800,12916323731298582),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]),((527,5042,5,0),[(14148475504056880,16506554754733027),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16318180760227671,-10878787173485114),(10001643051628343,12916323731298582),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]),((527,5042,6,0),[(14148475504056880,16506554754733027),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-14205578924401130,-10878787173485114),(11356370495249692,12916323731298582),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]),((527,5043,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12378143575827807),(-19037877553598949,-16318180760227671),(12916323731298582,16861918717926590),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11301783264886259,11839963420357033),(-19037877553598949,-16318180760227671),(12916323731298582,16412126569030559),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(12916323731298582,15959915446702675),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,6,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12320154506449846),(-13598483966856393,-10878787173485114),(10053420035824296,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,7,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(9213938977219270,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,8,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(9250463530485215,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,12,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,16607608013016352),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,14,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12686474417836400),(-16318180760227671,-10878787173485114),(10920174173196737,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L5037S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5037S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5037S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L5042S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5042S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5042S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L5042S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5042S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5042S2O0.localLedger at h
  simp at h
theorem linksP527L5042S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5042S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5042S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L5042S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5042S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5042S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L5042S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5042S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5042S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L5042S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5042S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5042S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L5043S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L5043S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L5043S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L5043S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L5043S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L5043S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L5043S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L5043S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S13O0.localLedger at h
  simp at h
theorem linksP527L5043S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0059
