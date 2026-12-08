import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0226
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0226
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30384,3,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-7989151551774637,-7534522176590841),(-14278408165199213,-13598483966856393),(-9631578307079638,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-565983578130308)]),((768,30384,6,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13866680530425708),(-7667173722031202,-7534522176590841),(-14784850643447973,-14278408165199213),(-9335045454942876,-8848711458958331),(-4079545190056918,-2719696793371279),(-1076360310941549,-862226758739038)]),((768,30384,7,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8057204905311877,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-467746739602461)]),((768,30384,16,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-85111547773838)]),((768,30384,18,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-345568765455512)]),((768,30389,13,0),[(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,-50554166825129)]),((768,30389,28,0),[(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1136429683059386)]),((768,30389,31,0),[(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,-220879584156341)]),((768,30389,33,0),[(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,-154054812597447)]),((768,30392,7,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3059658892542689,-2719696793371279),(-1076360310941549,-101237316743586)]),((768,30392,10,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8657871244604521),(-3059658892542689,-2719696793371279),(-1076360310941549,-123269646696623)]),((768,30393,0,0),[(71921417145622478,73100456770960552),(345753370130390018,346195509989891795),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-7938157293193922,-7803612254326228),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-539541323422150)]),((768,30393,1,0),[(71921417145622478,73100456770960552),(346195509989891795,346637649849393573),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-8072702332061615,-7938157293193922),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-543003690815673)]),((768,30393,2,0),[(71921417145622478,73100456770960552),(345753370130390018,346195509989891795),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-8072702332061615,-7938157293193922),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-573584213149429)]),((768,30393,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-15638256561884852,-14958332363542032),(-7975232186334331,-7534522176590841),(-14958332363542032,-14278408165199213),(-9582833506440801,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-565737141158699)]),((768,30393,4,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9648343947484443,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-302161270807064)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30384S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30384S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30384S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30384S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30384S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30384S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30384S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30384S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30384S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30384S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30384S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30384S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30384S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30384S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30384S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30389S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30389S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30389S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30389S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30389S28O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30389S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30389S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30389S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30389S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30389S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30389S33O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30389S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30392S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30392S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30392S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30392S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30392S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30392S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30393S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30393S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30393S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30393S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30393S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30393S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30393S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0226
