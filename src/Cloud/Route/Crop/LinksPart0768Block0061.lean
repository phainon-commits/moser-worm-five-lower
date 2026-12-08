import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0061
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0061
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,26218,6,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2412984725212748)]),((768,26225,2,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3185645335714524,-2152720621883098)]),((768,26226,0,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-9821787837341632,-9687242798473938),(-17763019681706163,-17678029156913310),(-10763603109415486,-10494513031680099),(-4079545190056918,-2719696793371279),(-3205159252755935,-2152720621883098)]),((768,26226,1,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-9821787837341632,-9687242798473938),(-17848010206499015,-17763019681706163),(-10763603109415486,-10494513031680099),(-4079545190056918,-2719696793371279),(-3160631262520197,-2152720621883098)]),((768,26227,0,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-17850136018113123),(-9956332876209325,-9687242798473938),(-18017991256084720,-17678029156913310),(-10763603109415486,-10494513031680099),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,26227,1,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17812859183565422),(-10094585818722225,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-3697972667596369)]),((768,26237,0,0),[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16402756199501866),(-9687242798473938,-9149062643003164),(-17848010206499015,-17678029156913310),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-5644793037971730,-4305441243766195)]),((768,26237,1,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-2719696793371279,-393187305899536),(-3420408977090093,-2152720621883098)]),((768,26248,0,0),[(71626657239287959,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-19037877553598949,-17718882389997097),(-9687242798473938,-9418152720738551),(-18017991256084720,-17678029156913310),(-10898148148283180,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,26250,1,0),[(71331897332953441,71626657239287959),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-17765782516228563),(-9687242798473938,-9418152720738551),(-18017991256084720,-17678029156913310),(-10898148148283180,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,26254,2,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3738059748311550,-2152720621883098)]),((768,26254,5,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3394860957123944)]),((768,26259,1,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-6437396308199442,-4305441243766195)]),((768,26259,3,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-3858843408013865,-2152720621883098)]),((768,26260,0,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19207858603184654,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9342748411745530),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,26260,1,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19207858603184654,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9845184397693790),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L26218S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26218S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26218S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L26225S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26225S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26225S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L26226S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26226S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26226S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L26226S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26226S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26226S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L26227S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26227S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26227S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L26227S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26227S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26227S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L26237S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26237S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26237S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L26237S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26237S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26237S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L26248S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26248S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26248S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L26250S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26250S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26250S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L26254S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26254S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26254S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L26254S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26254S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26254S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L26259S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26259S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26259S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L26259S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26259S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26259S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L26260S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26260S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26260S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L26260S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26260S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26260S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0061
