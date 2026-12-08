import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0236
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0236
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30600,17,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8262996349852617,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,-184327649004661)]),((768,30604,4,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11556919749824172),(-8311310246079107,-8072702332061615),(-11745660926463658,-10878787173485114),(-9604439255437133,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,-706182435970203)]),((768,30604,16,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11556919749824172),(-8311310246079107,-8072702332061615),(-11745660926463658,-10878787173485114),(-9604439255437133,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,-698009663654421)]),((768,30608,2,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1122384937405453)]),((768,30612,2,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(-11218749272656524,-10878787173485114),(-8610882487532389,-8072702332061615),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,-679924198342820),(-3146938878501110,-2152720621883098)]),((768,30615,24,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-135158429136941)]),((768,30619,0,0),[(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8576949125348048,-7534522176590841),(-12238635570170754,-10878787173485114),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,30624,18,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-581707986301265)]),((768,30624,21,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-755420831128200)]),((768,30624,24,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-886314171274036)]),((768,30625,0,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-7265432098855454,-6996342021120067),(-16318180760227671,-15638256561884852),(-9149062643003164,-8879972565267777),(-5439393586742557,-2719696793371279),(-2152720621883098,-485869224503000)]),((768,30625,9,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-65188343598292)]),((768,30625,12,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-70791542110681)]),((768,30625,13,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-134218077534746)]),((768,30626,0,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-7534522176590841,-7265432098855454),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-98262058685760)]),((768,30632,5,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4236915192412066,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30600S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30600S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30600S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30604S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30604S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30604S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30604S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30604S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30604S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30608S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30608S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30608S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30612S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30612S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30612S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30615S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30615S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30615S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30619S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30619S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30619S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30624S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30624S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30624S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30624S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30624S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30624S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30624S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30624S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30624S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30625S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30625S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30625S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30625S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30625S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30625S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30625S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30625S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30625S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30625S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30625S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30625S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30626S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30626S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30626S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30632S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30632S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30632S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0236
