import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0008
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,1893,6,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(5439393586742556,6799241983428195),(-9898658338229337,-8610882487532389),(-1359848396685640,0),(-12691212204644394,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-3163653358014147)]),((848,2011,2,0),[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-1076360310941549,-338958922354413)]),((848,2154,3,0),[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1110839869688697)]),((848,2306,5,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-617435582577150)]),((848,2306,6,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-716963693190158)]),((848,2329,2,0),[(68384298269608258,70742377520284405),(341331971535372243,342216251254375798),(0,3537118876014220),(1359848396685639,2039772595028458),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8890705904187695),(0,1359848396685639),(-1076360310941549,-192552302788151)]),((848,2329,5,0),[(68384298269608258,70742377520284405),(341331971535372243,342216251254375798),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8795753450796096),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,2337,4,0),[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8723607946493442),(0,1359848396685639),(-2152720621883098,-851632851263581)]),((848,2337,5,0),[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-8423000957989776,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8912082510034986),(1359848396685639,2719696793371278),(-2152720621883098,-1072202587765560)]),((848,2420,0,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-362832323835118)]),((848,2779,5,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-341923371773133)]),((848,2780,3,0),[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-16801669201823)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L1890S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1890S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1890S5O0.localLedger at h
  simp at h
theorem linksP848L1890S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1890S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1890S6O0.localLedger at h
  simp at h
theorem linksP848L1893S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1893S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1893S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L2011S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2011S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2011S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L2154S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2154S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2154S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L2306S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2306S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2306S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L2306S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2306S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2306S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L2329S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2329S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2329S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L2329S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2329S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2329S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L2333S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2333S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2333S2O0.localLedger at h
  simp at h
theorem linksP848L2337S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2337S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2337S0O0.localLedger at h
  simp at h
theorem linksP848L2337S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2337S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2337S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L2337S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2337S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2337S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L2420S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2420S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2420S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L2779S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2779S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2779S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L2780S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L2780S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L2780S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0008
