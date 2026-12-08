import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0253
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0253
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34624,8,0),[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4103246193743888,-2152720621883098)]),((768,34624,12,0),[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10448972992536099,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,34624,20,0),[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2186423399766516)]),((768,34624,22,0),[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10745595916665408,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,34624,23,0),[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10647245227138980,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,34625,3,0),[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10186225063939960,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-125891822543663)]),((768,34625,4,0),[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3992686065483674,-2152720621883098)]),((768,34625,8,0),[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10186225063939960,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-105868458312404)]),((768,34625,15,0),[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2227306716895815)]),((768,34625,16,0),[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2230575969937316)]),((768,34626,6,0),[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-53796758556836)]),((768,34626,7,0),[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-12611520108518)]),((768,34626,10,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-559858682637084)]),((768,34626,11,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-528008505496380)]),((768,34626,24,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-494305007037020)]),((768,34626,29,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8706244948634062),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34624S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34624S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34624S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34624S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34624S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34624S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34624S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34624S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34624S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34624S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34624S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34624S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34624S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34624S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34624S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34625S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34625S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34625S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34625S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34625S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34625S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34625S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34625S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34625S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34625S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34625S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34625S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34625S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34625S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34625S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34626S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34626S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34626S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34626S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34626S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34626S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34626S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34626S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34626S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34626S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34626S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34626S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34626S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34626S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34626S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L34626S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34626S29O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34626S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0253
