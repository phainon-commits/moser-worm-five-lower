import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0197
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0197
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,29365,1,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8610882487532389,-8476337448664696),(-14958332363542032,-13598483966856393),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1131946980134286)]),((768,29395,5,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2284741663375627)]),((768,29395,6,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-341180457978602)]),((768,29395,9,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-410076164790145)]),((768,29414,1,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-874052130496602)]),((768,29414,9,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2739094337398318)]),((768,29414,10,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2285341182558022)]),((768,29414,11,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-339064126441708)]),((768,29414,15,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-374520786164011)]),((768,29414,16,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-409963034367506)]),((768,29423,0,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7938157293193922),(-16318180760227671,-14958332363542032),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1237942980388138)]),((768,29428,1,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8610882487532389,-8476337448664696),(-14958332363542032,-13598483966856393),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1087390166860934)]),((768,29444,1,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-863462546476788)]),((768,29444,12,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2592194123312896)]),((768,29444,13,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2435321858788565)]),((768,29449,0,0),[(71921417145622478,73100456770960552),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8432397268252322,-8072702332061615),(-14958332363542032,-14278408165199213),(-9956332876209325,-9687242798473938),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L29365S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29365S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29365S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L29395S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29395S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29395S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L29395S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29395S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29395S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L29395S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29395S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29395S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L29414S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29414S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29414S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L29414S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29414S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29414S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L29414S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29414S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29414S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L29414S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29414S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29414S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L29414S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29414S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29414S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L29414S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29414S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29414S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L29423S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29423S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29423S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L29428S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29428S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29428S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L29444S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29444S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29444S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L29444S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29444S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29444S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L29444S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29444S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29444S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L29449S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29449S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29449S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0197
