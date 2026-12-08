import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0832Block0004
import Cloud.Route.Crop.Target0832
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0832Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((832,3514,4,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-321370384225695)]),((832,3693,16,0),[(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3868500566766828,-2152720621883098)]),((832,3837,1,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-361628241438745)]),((832,3837,2,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-361363069492685)]),((832,3873,1,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-560355159460006)]),((832,3924,1,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4759469388399738,-4079545190056918),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-298428687435899)]),((832,3924,2,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4759469388399738,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-259165945596513)]),((832,3924,7,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4759469388399738,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-137235128997114)]),((832,3946,1,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-8603008754231864,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,3946,4,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8578482510949175,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,4294,30,0),[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8456232479208188,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((832,4294,32,0),[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(0,679924198342819),(-7819914204113398,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((832,4294,33,0),[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(0,679924198342819),(-8398288806114469,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((832,4295,25,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8326740659266389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((832,4303,0,0),[(66026219018932111,67205258644270184),(339563412097365133,340447691816368688),(5305678314021330,7074237752028440),(679924198342819,764914723135671),(-6458161865649292,-5398536930923051),(-3484611516506952,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0832.rows batchQueries = true := by native_decide
theorem linksP832L3513S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3513S4O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3513S4O0.localLedger at h
  simp at h
theorem linksP832L3514S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3514S4O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3514S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP832L3693S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3693S16O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3693S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP832L3837S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3837S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3837S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP832L3837S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3837S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3837S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP832L3873S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3873S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3873S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP832L3924S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3924S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3924S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP832L3924S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3924S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3924S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP832L3924S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3924S7O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3924S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP832L3946S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3946S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3946S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP832L3946S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3946S4O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3946S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP832L4294S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4294S30O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4294S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP832L4294S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4294S32O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4294S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP832L4294S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4294S33O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4294S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP832L4295S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4295S25O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4295S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP832L4303S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4303S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4303S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0832Block0004
