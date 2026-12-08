import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0000
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,150,4,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(14148475504056880,21222713256085320),(0,1359848396685639),(-9895401334978823,-8610882487532389),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-3007211277326223)]),((848,150,5,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(14148475504056880,21222713256085320),(0,1359848396685639),(-9895410702466048,-8699808043758654),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-3117448587565147)]),((848,153,4,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(0,1359848396685639),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-9154369684804056),(0,2719696793371278),(-2152720621883098,-152068905305762)]),((848,189,1,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-12916323731298583,-11839963420357035),(2719696793371278,5370279545421079),(-4305441243766195,-2152720621883098)]),((848,216,1,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(679924198342819,1019886297514229),(-9687242798473938,-9149062643003164),(-3569602041299804,-3399620991714099),(-11766482688836857,-10763603109415486),(0,1105429064952390),(-3229080932824647,-2650420982751184)]),((848,243,1,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-672930738625461)]),((848,276,4,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-9137103964696628),(0,2719696793371278),(-2152720621883098,-80191455252929)]),((848,303,0,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2169272251233609)]),((848,309,0,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(1359848396685639,2039772595028458),(-9687242798473938,-8610882487532389),(-3059658892542689,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2672992303507625)]),((848,309,2,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,-629094501292487)]),((848,332,1,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-374448007994032)]),((848,369,2,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(0,1359848396685639),(-11440072596484150,-10763603109415486),(-4079545190056918,-2719696793371279),(-12916323731298583,-11839963420357035),(254257382290649,2719696793371278),(-4305441243766195,-3567592377520083)]),((848,369,3,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-12916323731298583,-11839963420357035),(2719696793371278,4881201596255570),(-4017683565431372,-2152720621883098)]),((848,372,3,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(0,1359848396685639),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2963519155181325)]),((848,398,6,0),[(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(14148475504056880,21222713256085320),(0,1359848396685639),(-12382612587810041,-10763603109415486),(-4079545190056918,-2719696793371279),(-12538329048526003,-9246148001178284),(2719696793371278,5439393586742556),(-4305441243766195,-2628325242115394)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L150S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L150S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L150S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L150S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L150S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L150S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L153S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L153S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L153S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L189S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L189S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L189S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L216S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L216S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L216S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L243S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L243S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L243S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L276S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L276S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L276S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L303S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L303S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L303S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L309S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L309S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L309S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L309S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L309S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L309S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L332S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L332S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L332S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L356S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L356S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L356S3O0.localLedger at h
  simp at h
theorem linksP848L369S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L369S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L369S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L369S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L369S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L369S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L372S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L372S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L372S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L398S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L398S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L398S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0000
