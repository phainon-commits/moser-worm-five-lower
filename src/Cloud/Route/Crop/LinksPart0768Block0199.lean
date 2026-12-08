import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0199
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0199
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,29525,7,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3111758199363973,-2152720621883098)]),((768,29527,0,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(6189958033024885,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-9821787837341632,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1347602388722878)]),((768,29527,2,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3205250045324423,-2152720621883098)]),((768,29535,1,0),[(71921417145622478,73100456770960552),(345311230270888240,345532300200639129),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1084007783396793)]),((768,29540,0,0),[(71921417145622478,73100456770960552),(345974440060140906,346195509989891795),(6189958033024885,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1190511789688612)]),((768,29540,1,0),[(71921417145622478,73100456770960552),(345753370130390018,345974440060140906),(6189958033024885,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1215541715553627)]),((768,29552,1,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8528811049651010,-7534522176590841),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1153868341392505)]),((768,29553,0,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8341792409797002),(-14278408165199213,-13598483966856393),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1310212423752537)]),((768,29553,1,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12238635570170754),(-8610882487532389,-8341792409797002),(-14278408165199213,-13598483966856393),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1449827615080725)]),((768,29554,1,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8333383648860746,-7534522176590841),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1341589903076353)]),((768,29554,2,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8394887687675879,-7534522176590841),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1241237453587552)]),((768,29571,10,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3180032049138969,-2152720621883098)]),((768,29579,2,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-11898673470999344),(-10225422953944712,-9956332876209325),(-3399620991714099,-2719696793371279),(-2152720621883098,-1233381734685537)]),((768,29581,5,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8610882487532389,-8476337448664696),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1082720114191336)]),((768,29581,7,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8610882487532389,-8476337448664696),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1082723717071037)]),((768,29581,8,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8341792409797002,-8207247370929309),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1138290930713386)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L29525S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29525S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29525S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L29527S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29527S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29527S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L29527S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29527S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29527S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L29535S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29535S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29535S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L29540S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29540S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29540S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L29540S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29540S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29540S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L29552S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29552S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29552S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L29553S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29553S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29553S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L29553S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29553S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29553S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L29554S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29554S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29554S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L29554S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29554S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29554S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L29571S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29571S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29571S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L29579S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29579S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29579S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L29581S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29581S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29581S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L29581S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29581S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29581S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L29581S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29581S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29581S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0199
