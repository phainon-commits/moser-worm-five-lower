import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0294
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0294
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,36285,17,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8513339563635127,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,36285,21,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8536742429026765,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,36345,6,0),[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-5919981710178518,-5381801554707744),(-6119317785085377,-5439393586742557),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-1076360310941549,-4002799348806)]),((768,36345,7,0),[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-5919981710178518,-5381801554707744),(-6119317785085377,-5439393586742557),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-1076360310941549,-90255739412206)]),((768,36356,12,0),[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-10878787173485114,-9518938776799475),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,-1151480352726)]),((768,36356,13,0),[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-10878787173485114,-9518938776799475),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,-154087238514764)]),((768,36438,4,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-598552890059511),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((768,36438,6,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-561334422162981),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((768,36467,0,0),[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(-9518938776799475,-8159090380113836),(-10763603109415486,-8614121476384393),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,36467,10,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-377647365169316)]),((768,36467,11,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-2152720621883098,-341102635777041)]),((768,36486,0,0),[(68384298269608258,70742377520284405),(346195509989891795,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-12046418515338863,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2499261444282180)]),((768,36486,1,0),[(68384298269608258,70742377520284405),(346195509989891795,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9956332876209325,-9687242798473938),(-5439393586742557,-4079545190056918),(-11915551115926881,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2645955573648654)]),((768,36486,18,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-138261229136214)]),((768,36486,21,0),[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2202769664974020)]),((768,36486,24,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2228741383593111)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L36285S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36285S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36285S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L36285S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36285S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36285S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L36345S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36345S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36345S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L36345S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36345S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36345S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L36356S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36356S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36356S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L36356S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36356S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36356S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L36438S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36438S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36438S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L36438S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36438S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36438S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L36467S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36467S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36467S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L36467S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36467S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36467S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L36467S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36467S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36467S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L36486S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36486S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36486S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L36486S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36486S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36486S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L36486S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36486S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36486S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L36486S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36486S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36486S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L36486S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36486S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36486S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0294
