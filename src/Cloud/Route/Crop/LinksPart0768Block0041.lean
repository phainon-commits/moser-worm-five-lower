import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0041
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0041
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,23201,1,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-8159090380113836,-5439393586742557),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-10763603109415486,-8621278957200180),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,23201,4,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-8159090380113836,-5439393586742557),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-10763603109415486,-8667501021471749),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,23204,1,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1606980904221803),(-12249006999824617,-11839963420357035),(-6779322562276337,-5439393586742557),(-11036901710930658,-9623662780374571),(-1359848396685640,-679924198342820),(-2152720621883098,-1476869388971278)]),((768,23204,2,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12685716371947121,-8650710881484972),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23204,3,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-2719696793371279,-1980925950209451),(-12139440545786186,-11839963420357035),(-6371823177048987,-5439393586742557),(-10898584276871094,-9902720945381195),(-1359848396685640,-679924198342820),(-2152720621883098,-1673533298075234)]),((768,23204,4,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-11771794054093393,-8682089081384728),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23204,5,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-12550189728504646,-8682089081384728),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23204,6,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-11256647108556843,-8986683737142453),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23204,7,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-12093176688110075,-8749657487314093),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23204,8,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-11535503512300160,-8848603372567274),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23205,2,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12319154347044599,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23205,5,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-11832862144464597,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23205,7,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-8857661732713782),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23205,10,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-12866811517283242,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23205,13,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-12699034056477211,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,23206,1,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-11437193895602334,-9470974179760082),(-679924198342820,0),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L23201S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23201S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23201S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L23201S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23201S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23201S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L23204S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23204S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23204S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L23204S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23204S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23204S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L23204S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23204S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23204S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L23204S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23204S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23204S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L23204S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23204S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23204S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L23204S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23204S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23204S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L23204S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23204S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23204S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L23204S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23204S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23204S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L23205S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23205S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23205S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L23205S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23205S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23205S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L23205S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23205S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23205S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L23205S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23205S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23205S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L23205S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23205S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23205S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L23206S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23206S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23206S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0041
