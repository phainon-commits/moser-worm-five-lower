import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0277
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0277
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,35079,6,0),[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9372319407186816,-8610882487532389),(-6799241983428197,-5439393586742557),(-10208258835044877,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-92186162356482)]),((768,35079,8,0),[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10541513678255248,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]),((768,35079,10,0),[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9372318686610875,-8610882487532389),(-6799241983428197,-5439393586742557),(-10208257393892996,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-71485456741266)]),((768,35091,5,0),[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9558924796739016,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,35096,5,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-10120152573662822,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-588367549142250)]),((768,35096,6,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9592695308760832,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1029538006911643)]),((768,35096,7,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-10120152573662822,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-555376700287925)]),((768,35132,3,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-10362601157442536,-9687242798473938),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1259841283216264)]),((768,35147,6,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-115227298626050)]),((768,35147,11,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-259299972721424)]),((768,35147,12,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9455973950409208,-8610882487532389),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-724160805682666)]),((768,35215,2,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9605969038158558,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((768,35215,3,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9605969038158558,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]),((768,35215,6,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9571916060368114,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1103318498023018)]),((768,35227,2,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(-2719696793371279,-2039772595028460),(-8956487281784920,-8610882487532389),(-6119317785085377,-5439393586742557),(-10597570162961114,-9722801059403833),(-2719696793371279,-1359848396685640),(-2152720621883098,-1709716298345439)]),((768,35227,4,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1124198627047388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L35079S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35079S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35079S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L35079S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35079S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35079S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L35079S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35079S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35079S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L35091S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35091S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35091S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L35096S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35096S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35096S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L35096S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35096S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35096S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L35096S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35096S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35096S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L35132S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35132S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35132S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L35147S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35147S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35147S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L35147S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35147S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35147S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L35147S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35147S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35147S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L35215S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35215S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35215S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L35215S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35215S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35215S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L35215S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35215S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35215S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L35227S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35227S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35227S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L35227S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35227S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35227S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0277
