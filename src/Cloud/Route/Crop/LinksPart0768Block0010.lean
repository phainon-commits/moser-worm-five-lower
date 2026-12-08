import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0010
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,6941,1,0),[(66026219018932111,70742377520284405),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-4305441243766195,-105264615674366),(-21757574346970227,-16318180760227671),(-10956800327670276,-8610882487532389),(-8159090380113836,-6799241983428197),(-2152720621883098,0)]),((768,6941,2,0),[(66026219018932111,70742377520284405),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-4305441243766195,-526515472147914),(-16318180760227671,-10878787173485114),(-12197879254550946,-8610882487532389),(-8159090380113836,-6799241983428197),(-2152720621883098,0)]),((768,7883,2,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-5990925293812619,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,8068,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-13598483966856393,-10878787173485114),(-9807363528311104,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324)]),((768,8174,0,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(-7018302293479065,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6552163158799589),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]),((768,8174,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-7876698470519047,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-5205014732919149),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]),((768,8672,1,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8043065043633815,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6588238793254678),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((768,8967,0,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8296230032798850,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-7479166181771017,-6799241983428197),(-2152720621883098,-1076360310941549)]),((768,8967,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7724856546634504,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-5595871696227499),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549)]),((768,9481,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4781253389869320),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((768,9481,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4499778413158664),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((768,9649,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(-9965192717684258,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L6941S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6941S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6941S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L6941S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6941S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6941S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L6941S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6941S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6941S3O0.localLedger at h
  simp at h
theorem linksP768L6941S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6941S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6941S4O0.localLedger at h
  simp at h
theorem linksP768L6941S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6941S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6941S5O0.localLedger at h
  simp at h
theorem linksP768L7883S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L7883S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L7883S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L8068S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L8068S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L8068S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L8174S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L8174S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L8174S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L8174S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L8174S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L8174S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L8672S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L8672S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L8672S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L8967S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L8967S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L8967S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L8967S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L8967S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L8967S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L9481S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L9481S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L9481S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L9481S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L9481S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L9481S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L9523S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L9523S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L9523S1O0.localLedger at h
  simp at h
theorem linksP768L9649S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L9649S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L9649S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0010
