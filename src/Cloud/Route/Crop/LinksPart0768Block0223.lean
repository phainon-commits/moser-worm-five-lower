import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0223
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0223
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30332,20,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-3314751647528218)]),((768,30332,23,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1124028571125459)]),((768,30332,24,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1317222907076487)]),((768,30333,1,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-161638874369939)]),((768,30337,7,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-7995057392181986,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-508408839918063)]),((768,30337,20,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1191840531722672)]),((768,30339,2,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8313210404833887,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,30339,3,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8543175010446531,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((768,30339,4,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8298269983286063,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,30339,5,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8066457820962288,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1145691245621081)]),((768,30345,1,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9031649116974001),(-4079545190056918,-2719696793371279),(-2152720621883098,-1229404876070584)]),((768,30348,2,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1203134118436236)]),((768,30351,5,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8611308347913152),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,30351,10,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8995061153025303),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,30351,11,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8628386718276081),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((768,30353,0,0),[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8341792409797002,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9285550534750103),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30332S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30332S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30332S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30332S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30332S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30332S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30332S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30332S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30332S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30333S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30333S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30333S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30337S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30337S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30337S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30337S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30337S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30337S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30339S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30339S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30339S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30339S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30339S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30339S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30339S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30339S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30339S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30339S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30339S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30339S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30345S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30345S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30345S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30348S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30348S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30348S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30351S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30351S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30351S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30351S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30351S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30351S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30351S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30351S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30351S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30353S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30353S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30353S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0223
