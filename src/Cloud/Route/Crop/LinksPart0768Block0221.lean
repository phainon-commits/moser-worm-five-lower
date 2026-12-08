import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0221
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0221
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30261,5,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1173557358387428)]),((768,30267,0,0),[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1128068119847225)]),((768,30274,1,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8598663681311377,-8072702332061615),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,30276,0,0),[(71331897332953441,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1171215486581196)]),((768,30276,1,0),[(71331897332953441,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1195830360704552)]),((768,30280,2,0),[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1112379740473287)]),((768,30291,5,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1209460775192766)]),((768,30299,5,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1157599483611789)]),((768,30299,6,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1098757972896357)]),((768,30299,13,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(8842797190035550,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2206768861443125)]),((768,30299,15,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1307167269828495)]),((768,30300,7,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(8842797190035550,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2437825139605443)]),((768,30300,8,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,12379916066049770),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3384679939662326)]),((768,30301,18,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1185304187367491)]),((768,30302,5,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8155611079185714,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-1076360310941549,-290013801604150)]),((768,30302,7,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8155042544768755,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,-347048828437051)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30261S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30261S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30261S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30267S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30267S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30267S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30274S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30274S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30274S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30276S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30276S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30276S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30276S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30276S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30276S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30280S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30280S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30280S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30291S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30291S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30291S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30299S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30299S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30299S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30299S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30299S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30299S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30299S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30299S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30299S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30299S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30299S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30299S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30300S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30300S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30300S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30300S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30300S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30300S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30301S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30301S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30301S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30302S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30302S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30302S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30302S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30302S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30302S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0221
