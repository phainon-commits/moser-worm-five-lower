import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0057
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0057
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,5013,3,0),[(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(2390593548441402,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16452290030795420),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,4,0),[(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(1890932500439543,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14968916723386277),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,5,0),[(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(3067460072853215,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15068500318346694),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,6,0),[(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1352178766520227,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16470210033856712),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,7,0),[(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1352256588721788,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17187742261463829),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,10,0),[(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16528614875552274),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,20,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(314751894213311,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16460137823362090),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,21,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(314779996674986,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16882946565018738),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,24,0),[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(304447658265887,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,25,0),[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(887000159569277,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5013,26,0),[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(101013938202069,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17219025345339455),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L5013S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S1O0.localLedger at h
  simp at h
theorem linksP527L5013S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S2O0.localLedger at h
  simp at h
theorem linksP527L5013S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L5013S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L5013S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L5013S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L5013S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L5013S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S8O0.localLedger at h
  simp at h
theorem linksP527L5013S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S9O0.localLedger at h
  simp at h
theorem linksP527L5013S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L5013S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S11O0.localLedger at h
  simp at h
theorem linksP527L5013S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S20O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L5013S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S21O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L5013S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S24O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L5013S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S25O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L5013S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S26O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0057
