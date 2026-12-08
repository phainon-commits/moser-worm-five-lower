import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0225
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0225
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30376,13,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-8558497337242756,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]),((768,30379,0,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-13938446066027803,-13598483966856393),(-8550393740217250,-8072702332061615),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,30379,6,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-14278408165199213,-13938446066027803),(-8610882487532389,-8072702332061615),(-14618370264370623,-14278408165199213),(-9687242798473938,-8678159780781840),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,30379,7,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-14278408165199213,-13938446066027803),(-8610882487532389,-8072702332061615),(-14958332363542032,-14618370264370623),(-9687242798473938,-8874138422166494),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,30381,6,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-33905980298606)]),((768,30381,8,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-90489206016889)]),((768,30382,10,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-7951222596000893,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-591466746261821)]),((768,30382,11,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-302611630769801)]),((768,30382,13,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-8008965228407246,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-504609242984444)]),((768,30382,14,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-215904007288022)]),((768,30382,25,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-117206000158332)]),((768,30383,6,0),[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-7976393754750222,-7534522176590841),(-14278408165199213,-13598483966856393),(-9574162816150217,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-574415037208686)]),((768,30383,9,0),[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14278408165199213,-13653876440833197),(-7731395052717505,-7534522176590841),(-14958332363542032,-14278408165199213),(-9391265510387208,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-772903444593682)]),((768,30383,10,0),[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8043742385017771,-7534522176590841),(-14278408165199213,-13598483966856393),(-9672685723326395,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-477635203232286)]),((768,30383,18,0),[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-95436680423533)]),((768,30383,20,0),[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8663793658258498),(-4079545190056918,-2719696793371279),(-1076360310941549,-372295647660119)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30376S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30376S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30376S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30379S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30379S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30379S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30379S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30379S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30379S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30379S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30379S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30379S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30381S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30381S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30381S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30381S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30381S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30381S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30382S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30382S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30382S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30382S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30382S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30382S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30382S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30382S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30382S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30382S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30382S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30382S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30382S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30382S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30382S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30383S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30383S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30383S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30383S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30383S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30383S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30383S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30383S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30383S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30383S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30383S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30383S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30383S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30383S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30383S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0225
