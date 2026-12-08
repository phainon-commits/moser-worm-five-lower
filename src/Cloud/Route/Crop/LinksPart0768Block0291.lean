import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0291
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0291
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,35916,4,0),[(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8268781854077922,-6458161865649292),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]),((768,35916,5,0),[(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-7762198233016839,-6458161865649292),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,35938,2,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8437439138107156,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,35947,4,0),[(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8166348381273306,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,35947,10,0),[(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8174566549873331,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,35947,12,0),[(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8174578079088377,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]),((768,36002,7,0),[(69563337894946331,70152857707615368),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-8839014578456656,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-8610882487532389,-7682624311344814),(-2719696793371279,-1359848396685640),(-1076360310941549,-161451524625440)]),((768,36003,26,0),[(70152857707615368,70742377520284405),(343984810692382908,344426950551884685),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-7534522176590841,-7265432098855454),(-10878787173485114,-10198862975142295),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,-195546295820426)]),((768,36003,28,0),[(70152857707615368,70742377520284405),(343984810692382908,344426950551884685),(3537118876014220,5305678314021330),(-8839014578456656,-8159090380113836),(-7534522176590841,-7265432098855454),(-10878787173485114,-10198862975142295),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,-403755993217079)]),((768,36003,29,0),[(70152857707615368,70742377520284405),(343984810692382908,344426950551884685),(3537118876014220,5305678314021330),(-8839014578456656,-8159090380113836),(-7534522176590841,-7265432098855454),(-10198862975142295,-9518938776799475),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,-116585584273665)]),((768,36006,27,0),[(70152857707615368,70742377520284405),(343984810692382908,344426950551884685),(3537118876014220,5305678314021330),(-8839014578456656,-8159090380113836),(-7265432098855454,-6996342021120067),(-10878787173485114,-10198862975142295),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,-171869611571444)]),((768,36009,17,0),[(70152857707615368,70742377520284405),(344426950551884685,344869090411386463),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,-210746845282727)]),((768,36009,30,0),[(70152857707615368,70742377520284405),(344426950551884685,344869090411386463),(5305678314021330,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-1359848396685640,-679924198342820),(-1076360310941549,-155242321747192)]),((768,36009,31,0),[(70152857707615368,70742377520284405),(344426950551884685,344869090411386463),(5305678314021330,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-1076360310941549,-201683441104637)]),((768,36028,10,0),[(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-4052237343500379,-2152720621883098)]),((768,36031,13,0),[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-3646697924830861,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L35916S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35916S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35916S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L35916S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35916S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35916S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L35938S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35938S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35938S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L35947S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35947S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35947S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L35947S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35947S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35947S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L35947S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35947S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35947S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L36002S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36002S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36002S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L36003S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36003S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36003S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L36003S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36003S28O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36003S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L36003S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36003S29O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36003S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L36006S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36006S27O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36006S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L36009S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36009S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36009S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L36009S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36009S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36009S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L36009S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36009S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36009S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L36028S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36028S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36028S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L36031S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36031S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36031S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0291
